(*         (Part D, ZD_P_SMALLS,           ): the P twin of                  (                          +               the image's modules and names, the relro bounds of                 ). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER C, helpers for the assembly (ZdInit2U).
   - [di_rest] / [di_log_cons]: the log as the state's event, then the rest.
   - [pv_heap]: a range inside a heap block lies outside the image (so apart from hook_X) and below ATOP.
   - [keep_lib]:          's statics, errno, the auxv and the heap survive writes that are each above ATOP (and below
     the auxv base) or inside a heap block.
   - [zs_msg0_msg]: strm->msg after deflateInit2_'s `strm->msg = Z_NULL`. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkPLem ZiEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdInitHookP ZdInitModelP ZdInitRawP ZdInitRepP ZdFrameP ZdEndWalkP ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.   (* image free: oZF, de_d, de_lb, de_slot, de_rc (qualified only) *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitLibP () := KReplay.lz_vm "#$'/I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6PState!s,&00I47Corelib4Init9Datatypes4list00C!t7V6Malloc<!s,%Blocks5blockI45stdpp9bitvector;definitions2bv00K!t_+7Numbers7BinNums1N02!sD=8positive!sKI3!uo<6option00!w&W7Dsl!w,$D!w,%ds!w,%!ve^8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!yJ/!wi4Z!uaY3Lib5Frame3ivlC:!{CVD17b2DP=R!vT%_iface5RHEAPC!x7^5VmRep>!sz$inj_cells!to_5DPImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!x1[4Step8rw!vDe:!x5&Rep6RERRNOK!#4W@2I!z5[Cells4cell00K!skf2!txB1!v6_;!v6&Tree8rauxv_ok!}$a5munch!sjbwmono!~v,5Lists7ListDef6Forall!#9c>prod00C<!v8]2Zd:ZdInitLibP1L6lib!v:^8RunConst7ATOP_loC56Stdlib6ZArith6BinInt1Z2le!#:R=Z!#:,H1!tvd4ATOPC4!ts&!wG%4List;!wD%_impl!wG25Logic3and00C!wb;3snd!s^82or!s]?fstK!x^A1!s}9ex00!u?72In!#?tj8blk_addr!xD<3add!t<psizeK!wE<1I!ug'9micromega:ZM!s1';!tl%!tR$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'!xR,!su35eKi!z24!yS-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op203K!uOA1!sF<!#Ep&2!vX<8B!t~&C!ye@CZ!sT$Checker_sound!zZ82eq!}\4!t~-bool!#I$-!sF8!~D;q!xp8!tt-=!tt0C!zY<4fi!u5/!#7%51K!#4n:!wz7!}-;!xNE5Psatz06!sOK!#>i<3nat!sEC1!u2N!z}F!#?~_>!#HE/PGRHEAP_block_range_proof!#IPl<r!t'-!#=2=t!sB<6modulo!#HReRAUXV_CELL!#Dnf1!#9m]9!#G\'2wz!#?9Z3Mem8bytes_at!sk\Arr4u64s!#Flj:!#Fl$list!uO_3le8!#BJc6SECRET!#>{<mul!z6=of_nat!#Ao;6length!t'=pow!#5c59SatDivModCZ_mod_nonneg!s,&!#;SE6!#3%D3!#;$H5!t<F5!{L^:!y+,D!#F[%disjoint_from!#L:`=!sr0!~0g4C!#^5?7Z_to_bv!#WM^!#\^%9d_sched32!ssi!#6o$!#HEW!#bL%relim7z!{:&!~jV6Common3Dsl8DslBytes4byte!ssf!u]%!vP$_ext!vRf5d_cfgI!#=N?!#MJ23Nat3sub!z%g5!#NN<app!sC,!#TO03map!|CaB!#[;&_transpor!#7L[!uE%:!st%!#ML;2ex01C!s@78eq_ind_!#OB+5Arith8PeanoNa!w6%add!sF?7add_0_r!#:\j>!#ZJ&_frame!#7f5;ZifyClasses7rew_iff!#9W=ax!sC=sub!t/B5mkrel!v]87iff_sym!t,34Znat5Nat2Z7inj!tm$!t3A6mkapp2!wM@sub!t7>;inj_sub_!ue6!sM-9is!#;,%!v2<8max_spec!#FcmA!#Fc$!x?$!#F]r@rclient_write_ok!#L0;1!#e=i5RLIBC!ssj4RCTX!srj:RSSP_GUARD!sxj8RGOT_SSPC;!sv]!#bN+RawP7zs_fai!|a93!|:$!#6y86firstn!sE<repea!#6Ja5csize!t1,7!}W&9MorphismsDiff_impl_subrelation!v<ai>ZiCopyWalkPLem>!#8p'cons2!t\?NReflexive_partial_app_m!sF&!sa?:respectfu!wQ-7Program6Basics4impl!sk?B!u{-_proper!sU5>!sU+_Prop@and_iff!ttHF!t//!u$8!sY4@!sY1f!sS@Fr!v_,!u5$_proxy!sY?I!sY,!sc0!s\7?R!y8'!s6%=iff_!wz+!yMb:ZiEnd!yL$9zs4!yJ%!#K>H1!uW?5flip!z5@Iiff_flip!{p5!ya<fli!#B4,!~R-6!#?l$".
(*      (             ): qualified ArmStmtP.x written D17b.DP.Tr2.ArmStmtP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the log after the state's event *)
Definition di_rest (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  [ZdInitHookP.zev_of (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n) ws 2;
   ZdInitHookP.zev_of (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) ws 2;
   ZdInitHookP.zev_of (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) hs 2;
   ZdInitHookP.zev_of (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) lbs 4]
  ++ (if ZdInitModelP.anyd bit n
      then ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n))
           ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))
           ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n))
           ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)]
      else []).

Lemma di_log_cons : forall bit n ws hs lbs,
  ZdInitModelP.di_log bit n ws hs lbs
  = ZdInitHookP.zev_of (bit n) n 1 5968 :: (if bit n then [] else di_rest bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold ZdInitModelP.di_log, di_rest. destruct (bit n); reflexivity. Qed.

Lemma hook_X_img' : forall a, HookP.hook_X a -> AddrP.img_lo <= a < AddrP.img_hi.
Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

Section L.
  Context {rc : runConstT}.

  (** a range inside a heap block: outside the image, below ATOP *)
  Lemma pv_heap : forall st LB (m : mem) A n,
    RHEAP st LB m -> (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) -> 0 <= n ->
    (forall a, A <= a < A + n -> ~ HookP.hook_X a) /\ A + n <= ATOP /\ (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A).
  Proof.
    intros st LB m A n HP (b & Hb & B1 & B2) N0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    split; [|split; lia].
    intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.

  (** r9 (ZdStmtDP r9,             's ZC placement ruling): a range in a heap block OR in the caller's frame
      [SP, ab) with ATOP <= SP: apart from hook_X, below ATOP or at SP and above, and outside the image *)
  Lemma pv_place : forall st LB (m : mem) A n SP ab,
    RHEAP st LB m -> ATOP <= SP -> SP <= ab -> 0 <= n ->
    ((exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) \/ (SP <= A /\ A + n <= ab)) ->
    (forall a, A <= a < A + n -> ~ HookP.hook_X a) /\ (A + n <= ATOP \/ SP <= A)
    /\ (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A) /\ A + n <= ab.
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
    RHEAP st LB m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch W m m' -> wmono psegs m m' -> Forall (lib_ok LB ab) W ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ RHEAP st LB m'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdInitLibP ()) [] "#+a[p%1p%2p%3p%4p%5p'2g0000g0019S1!s-$YS11O1g002gS12g003JS13g003hS14Q!s%1g004MS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g0052Q12Q13Q!sJ%<O1S1=O1pB1000S1>Q1>g005Tg006`S1?g007iS1@g008jS1AO3Q!sn$9mS1BQ!t|$:K!ty$;MS1Cp,2rcf7f6f5O4g00<]S1DQ1@Q1Ag00=nS1Eg00?6S1Fg00@CS1Gf6f4O7g00ANS1HQ1Ef7g00BTS1Ig00CbS1Jg00DBS1Kg00EGS1Lf4!t@$FLS1MQ1KO1O3!t<$FlS1N!tQ%8f4O3g00H=f4f9f8!s3$IAQ1Ef:f9!s4$JES1Og00JfS1PQ1BQ1BO2S1Qg00KFS1Rf<f7O2f6!sS$LY!s~$!tF$MbS1Sg00N>S1TQ!wV4!s%Vg00N\S1UQ!s%94Q!sA<!s%5!xv&VO1!s${S1Wg00OAS1X!v3&O2g00PGS1YQ1QQ1Rf>f9O2Q!vj$PgS1ZQ!vO$QBS1[!w0%f0O3S1\f:!sa$Q_S1]Q1SQ1\Q!vqE9!t[1^!s3/_O2!sn$!w^J!v{/4!v]/`!sw'aO1!s$=S1bg00R9S1c!uM/dO2O2S1eO2i202ivpB0120S1f!v<$!z&&Q1Rf@f;f0O3Q!v?$Q!v:+1O3S1gf<O2Q!v5&gQ!uP+bQ!t;+!sN$hO2O2O2!}x%f0!t',Cf>g00RVS1i!sV'f0O4S1jO3!s~$!tC%!x2'!s}+Q!sV+2f1O4S1kO3S1lO2S1m!tu/Q!s?%nf?O2!x4$S6S1oQ11!s%$Zg00SPS1pQ11f0fE!u\'g00SgS1qf0!tA83f2O4S1rO3S1s!uh&!t>+!s<$tg00U8S1uQ!sk%g00UUS1vf0O1O2S1w!wC%xO2i211b!wB$1O2!ue'tf@O2S1y!vx't!vx0s!vk%f0!v<5sO2S1zQ1y!sr,!vY>4f3O4S1{O3S1|O2S1}!uA1!s?$~fA!ss,[!si35f4O4S20O3S21fB!x{+21!x{7Q!sO%!u5$S23O2S24f0!tuC6f5O4S25O3S26O2S27!tZ97f6O4S28O3S29fD!x]$VfS2:Q1Sf7fE!tk'f7!tj$S2;!tm%f8O2S2!{/$!sw%Mg00WAS2=O1Q10Q2=!x/$WmS2>Q1Bg00XKS2?!z;$O2f1g00XiS2@Q1BO1O4S2Ag00YGS2B!s8$g00YeS2Cg00ZIS2D!s;'[4S2Eg00[SS2FQ2Fg00\3S2Gg00\SS2HQ!sQ&Q2EQ!sG$Q!sB$]7S2I!tU%]bS2J!u$$5O2S2Kg00^ES2LQ!s<&4!#30$2S2MO4g00^lS2NO7S2Og00_LS2PQ2FO1Q2OO8g00_n!tA,GO2S2Qg00`Pf0f2g00aBS2Rg00a\S2Sg00b<S2T!w&$b\S2UQ!s;$c6f0f2O2Q2TO3dg00cb!ty%dAS2Vf1O3O4S2Wi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|5$5i264__x2!s4$6S2X!w}'Sf0f!|S$Sf1f!yx$Y!#3w$pB1125!s+$6S2Zf0fFf8f1O3i277__arith!t8$7g00d_S2[Q2;Q2<!t#'JQ2=g00e9S2\g00eeS2]!uM%fNS2^!s1%g7S2_Q2_g00gVS2`O1O1S2aO2S2bQ!sV$Q!sQ$Q2_Q!sD$2S2c!s9'`O2S2dO3S2eO3g00h5S2fO2Q1M!z<$O3!zF'Q2AQ!yn&Q2C!y97Q!yP9Q!yK$Q2MQ2LQ2KO4Q2NO7Q!xq+!srUg00haS2g!vA$WO2S2h!t&$M!t&4!t_@!sf%bO2S2i!tj0O8O8Q2QQ2W!y=%!y1%!y$%!xx%!xp%!xm,1f0!#3y%W!zC$!~<%!xx$j!xx+!x~2f0!#4&+f9f2f=O4!xz%O3O4!#5N;8f7O4S2kO3S2l!#3a+Q2l!#5N8!sO$m!#7_$ei282H!z~%8i292H!{@%9!u7%n200100001012!s/$00i2:1H!sK$:!#:2$!#:a+Q!#:\&F!#=:+!#:W%|!tW&~Q!#9g%2nO2!#9b+!sj6G!sj32!vf&21!sj+o!sj'Q!#7c$!sg0I!tS4!uy+8O3!sr&9!sr+p!#9Q%!sd$1fJ!sd/1O1Q2m!sY&lQ!#<:$1O1Q1vf1O1!vj%S2q!wj<9f8O4S2rO3S2sfF!wj,s!wj9!sO$t!#<K+!tc$3fL!tc/4!#:@7;f:O4S2u!uX'!tZ+2uO3!u0&!s`$vf4!u0,v!s},5!s}8<f;O4S2wO3O2S2x!t$1w!t$+!sc$vf5!t$%S2y!v0<=f<O4S2zO3S2{fJ!v0,{!v09zO3!v,,!tw$7!tw8>f=O4!tt%|!tH9?f>O4!u$+8!u$%8!u$'}g00iD!#M'$SfRfQf9fKf5O7g00jg!s>$Q1qf9!s]%9!#5g$Zg00l>S2~Q2VQ1qf:O!#Ax%2U!#4L$lZS30!s@&Q1TQ18O1S31O2Q2V!xB+2VQ1v!sb,1S!tq&!sZ$!s?&S32!#3'+!vS+32!vS0!tO&!s$'!ss%fAfO!sW'fA!sV-fB!vw+!u7+<!u70Q!u2%=O1Q!u&9=!u&4=!u&%!s?$S33!u&73!u&2=!u&3!tJ/>!tJ<>!tJ4>!tJ%!s?$S34!tJ74!tJ2>!tJ,!vL&EfS!vL+E!vL/F!vL,!tn-@!tn<A!tn4A!tn%!s?$S35!tn75!tn2A!tn3!t'&B!t'4B!t'%!s?$S36!t'76!t'2B!t''!uq&IfW!uq+I!uq/JO!}8-!tO%D!tO4E!tO%E!tO%7!tO77!tO2E!tO1!so&F!so%F!so%8!so78!so2!sR$!u>+Mf[!u>+M!u>/N!u>/!t;%H!t;%H!t+%!t84!sK%I!sK%I!s?%!tH0!s:$O2fYQ!#YH&bf^O3Q1o!#4,&oQ10!#?`$!s-+oQ2SQ2S!sK-ZQ!#Zq$gg00m:S39Q1JQ1Kg00nGS3:g00oLS3;f3O1O1Q!#Zl'S3<O4Q1Zg010TS3=!si$f3g011YS3>g012ZS3?f2f1f0O3S3@O1S3A!#?;$!sU&Q1uf0Q1T!#^$$3BO2S3Cg013mQ3;g014m!v3'1O1S3D!#?x+!#@B'c!wA+cf3!x<-!tX$65S3EQ3Bg016RS3Fg0172S3GQ1;Q3@O2!xU%HO2g017R!#W8&5!u_%T!#Wl$2S3IO2S3J!t5'Q3C!t6/0!}:%3I!s;+2Vf0O2Q2~f0!s=$O2O2S3K!|['!s$%i2;3rndpB012;O2i2<1r!s3$<O2i2=2vs!s4$=O2i2>2a!#WF$>!tR&Rf`!y|+R!y|/S!y|,!xmSiQ39Q!xB&!wf&if3Q!wx1iQ3CQ!wN8e!wN+e!wN'!vQ+e!vQ%!uy3!ur'!um'!ug'!u/RjQ!zq'Q3:Q3;f4!zg1!u6/jf4!uH2j!uH<f!uH+ff4!x`/4Q3H!x`0ff!uWO!sZ&Vfd!x2+V!x2/W!x2,!usEl!us36!us=lf6!us2l!us<h!uR+hf6!us/6!us4h!usI!u<?m!u<37!u<=mf7Q3>Q3?f3!#3`&LO1!sH0!uL<i!u'+if7!uL/7Q3EQ3BQ3FQ!~|&L!~|%!ua1i!uaG!sR&Z!vb%!xN$Z!xN/[!xN+!v&8o!v&39!v&=of9!v&&5!v&'M!v&1o!v&<k!uL+k!#g/$!v&'9!v&4M!v&7k!v&A!uP6p!uP3:!uP=pf:!uP&6f2!uP%N!uP1p!uP<l!tr+lf:!uP/:!uP4N!uP7l!uP?!sJ&^!t4%!xL$^!xL/_!xL+!uq/r!uq3<!uq=rf<!uq&8f4!uq%O!uq1r!uq<n!u;+n!#hi$!uq'<!uq4O!uq7n!uq9!u?,s!u?3=!u?=sf=!u?&9f5f1O3S3P!u?1sQ1uf1Q!#>7$Q!uI9o!tk+of=!uI/=!uI4P!uI7oQ3Q!s]/1!#=F61!#=F$1!#=F'!ut4Sfbfp!xa+b!xa/cO!xa+!vB$u!vB3?!vB=vf@!vB&<!#uf$S3R!vB1v!#9i%!vB$S!vB9r!ts+rf@!uc/@!vB4R!vB7rQ3S!s]/4!vB74!vB%4!vB<!t~%wfA!uH&=f9f5O3S3T!uH1wQ1uf5!uH&U!uH9s!tj+s!#kG-ufA!uH4T!uH7sQ3U!s]/5!uH75!uH%5!uH6!sm&fft!xb+f!xb/gO!xb'!uJ%yfC!ul&?f;f7O3!ui1zQ1uf8!ui&V!ui9v!tD+vfD!u2/D!ui4?f@f<f8O3!uq7vQ3V!se/8!uq78!uq%8!uq:!u+%{!#8]%!u+$W!u+9w!tF+w!#a>$!tE'E!u+6Af=f9!u+9wQ3W!se/9!u+79!u+%9!u+4!sk&jfx!wu+j!wu/kO!wu1}Q1uf;!uP$!uM9z!sz+zfH!tf/H!uM6Df@f<!uM9!xg$<!t7$!sl/<!uT7<!uT%<!uT:!tl-{!t-+{fI!s~/I!tl6EfAf=!tl9!xO$=!tl4=!tl7=!tl%=!tl2!sp&nf|!w@+n!w@/oO!w@'!u80}!s`+~fL!tJ/L!u86HfDf@!u89~Q!#5<$!u82@!u87@!u8%@!u82g017oQ1qfk!#YF&!#Vh%!s8$!s5+!s@-!#Yu$m!sU&!#}n&!s+%!#A'&!s%/JQ2=Q2\!#om3!s%/aO1S3XO1S3YO1S3ZO1S3[O1S3\O2S3]!sb03YO2S3^Q2cO3O3Q!#p9$!t31!sX3[O2!s71XO2S3_Q2eO3!skLZ!sk+3_Q2dO3S3`!sc?3`!sB+!#r#&!t<&!#r,'>!t,$!s+%?Q1Bf4O2S3af2!s5&6O2O4f1!sI05O2f3Q!#yg'O4!#rq`!#x{$6O2S3b!#qx9!s}8g018`S3c!#s@U19DS3d!tL-U!#Vw+O2S3e!s>'`O2O3S3f!tf$!#s1$_O2S3g!tq+!uQ@iQ2LQ3e!#sX&!#uF_Q!tT%3b!#v:e!uB&2V!}4$9g!tr,!s|aK!tp$f!srg3eQ!$#0+!$3:%2S3h!tvhh!vh8g01:NS3i!s`9OQ!z%V!v1'!yF'S3j!yIH!u]'S3kO7!#z&$!s$,!#z4Fi2?4__x3!s4$?i2@4__x!sH%@i2A4__x!sP%Ai2B4__x6!s4$!#6:4BQ1Sf3f!#dE-f5!#W9$!#9[+5!#8L$!sC$6f7O2!#Ca%Q2V!#U>$Sf4Q1uf8f9!sP&f9!s?&Q1W!#R]+f7f8!t7%!$/C'!sW$!#810!s+D!#|L'!s+$?!s+$@!s+$A!s+$Bf0Q1vfmO1!#9>&!#;_+tp+01Bfsf3fSfTf`fdfefxO=!#}'$i2C6__sat6!s6$Ci2D3_H!vh%Di2E2AB!s2$E!#|:'1!#|:2!sF$:i2F3_H!wW%F!sSEG3_H!x:%G!sSEH3_!#}u%H!sSEI3_!#~>%I!sS%i2J1x!sX112J!sX-K3_H!s3%K!t,7!sS1L2_!#~w$L!sRC!s+$>!sL?2!sx$M2R!w6%Mi2N2R!va%N!u_EO2R!v`%O!sREP2R!v_%P!sREQ2R!v^%Q!sR?212:!#AU&!#z<3@f?O4S3lO3S3mfM!|y+3m!#n0/!#{>&!sO%n!|#%ei2R2B!t|%Ri2S2B!t\%S!$'T<!u0'T2H!$=Q$T!sRC!s+$1!sL7!x0/f0O1!sD-2!u}$!s'$!t@'U2hi!s2$Ui2V2lo!s2$V!z6'W1pi2X1z!sj$12W!t0'X12Xi2Y1a!sU$Yf8f1O6Q1OQ1QQ1ff8O3!#4X'Q1_f1O2S3o!#4<%2!#4h$bO2S3pg01;2!s\$!wO%\f?O2Q1e!#\J%0f=f3f2f4!su'!sO-A!sO0Q1jO1!sC'n!sC%!#5s$!#HJ-Q1lO2O2S3q!#69+7f6O2!#kg$Sf2f7!#Hj,~fCO2Q23!#6{0!#C[1^!#D/,!#ET=!sM'2bQ2d!sM-!#D5+!#D17!#D#$!#C_&f1!#Cw%3O2O4S3r!#CnB!#;gV!#Cz$!#B/+3k!#>wb!#C^$KQ2MO3S3sQ2LQ2i!#?ygg!$9s8!umXs!#=~/!vBG!$9P+7!#>FL!s+$?!s+$@!yo1]Q1Sf!$&n%2j!#=U'1!$9q$b!s7&_!s5%!z}'3f4!#=s%1Sf6!y/$2!#<qLf0f6f7f:f;f1f8f9O7!#<D$!#3k,!#8u20!#49+i2Z2!#9o%Z!#3K$!#3E$O6i2[2Hk!s4$[i2\2H!#30$\i2]1!s=%]!#3A$!ur&3oQ!~k$<M!~P%O3!u44]!s+$Y!~B$HQ1Ef?Q1F!#}/&1=Yg01>^S3tQ1<Q1T!#Eu%!#bC-S3u!#W}%!se'u!sh$TQ16O1S3vO2S3w!#c,%1LQ3tQ1:g01?DS3xQ1?!$Zo$f=O4!s~%!sN3@QS3y!sN6!#ck'3!tM731O2S3z!#dL,!su&A^S3{g01BfS3|g01D3S3}g01EES3~!t511O2!t924!#y$&=O1S40Q40Q1ZQ2Ug01FNS41Q3GQ1=f0O2S42g01FmS43!#T03!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%73\O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$0S44Q3GQ3|Q3}Q!%`R->O4O1S45O2O2O3!%aW%@Q1G!%ce'GDS46Q44g01HIS47Q1=g01HfS48Q1BQ1=Q3tQ1<O1S49Q45O4f0!&sA$!%aH+O2i2^4restpB012^O!&9c+!'?R%Q1EQ1FQ1Gf?f>O7!%c2/I!%cv'!&m'$!&HH0!&d\&?f<O3Q!'@_&BfAf?O4!t7%f8!ss&AQ1FQ!%ea0BQ!%eN3Q!%eI-@!%eI7Q!%eD-@!%eD@BQ!%e93Q3{!wQ6@!%d}<!%du,Q41Q42Q43Q!xA;A!xA%:!xA0C!xA+Q!x<$Q!x7$Q!x2+49Q4:!x&9!wz4!sw&!vWAA!vWEA!vWAC!vW<!uR&!vEaB!vE%;!vE0D!vEF;!vEC!{?9CfB!{?/C!{?0A!{?=Cf@!{?-FfEfC!{?+!&Q[&E!wSBC!wSEC!wSAF!{+KD!{+jE!we%<!we0G!weF<!weH!su&!yx<<!u9fF!u9%=!u90H!u9F=!u9A!yv9GfF!yv/G!yv0E!yv=GfD!yv-JfIfG!yv4I!xlKG!xljI!vY%>!vY0K!vYF>!vYC!tWRJ!tW%?!tW0L!tWF?!tW?!x09KfJ!x0/K!x00I!x0=KfH!x0-NfMfK!x0-!ubML!ub%@!ub0N!ubF@!ub9!tF,!%xA$1O!tM@M!tM%A!tM0O!tMFAO4f1!tM3!w%9OfN!w%/O!w%0M!w%=O!'5P$!w%&RfQfO!w%-!u[/3!u[AO!|/+!uX'R!uXE!sj2P!sj$4f4!uj42:!uj6RfQO7S4!&i7,R!um0P!um/S4CO4S4D!us/RfOO3S4E!uv+UfTfRO4S4FO2S4GO2!tG$!t%'T!'T]0U!s21U!'T~3U!&%;$4H!#F34I!s95J!#CG1RQ1uQ4JQ3vO2S4K!#;L>Q!#;LDQ!#;L4S4LO4S4M!tA61O2S4N!#5oGQ!{C%O!#5r2S4PO4S4Q!#4GSR!sw%R!yb%S4S!tk&S!wGL!s2'!w?5!w<5T!}:CR!~a5S4U!#5H+S4VO2S4WO2S4XO2g01IBS4YQ1EfNfSfR!vn$ufAfIfHfD!s4$Fg01JSS4ZQ3u!tT%[Q!&9j%!&9f+!&9U$!&9B+!&6qEgQ1BQ4JO2S4\!&60'!&5S8!&4d$!sS&]f!&BY$7Q4]e!tXbd!tR$\!&U]&!&2R'3!&9W1!te>!zA$!s`+Q1bO2!to+!sF+4[!sA&eO4O:Q2:Q4MQ4XQ!w@0KQ4Lf=!w@'KQ3FQ4ZQ4L!w;%^!w;g!ug2!}c%_O3S4`!wIJKO2S4a!wI,a!wIi`!t`'BO2S4b!wGRK!&hC$!wB7KQ4^!wB4QQ4W!wB1NQ4Pf9!wB'N!wB'P!wB%c!wBw!y~$S4d!w?JNO2S4e!w?,e!w?idQ!w4TN!w4=NQ4c!w4/g01K\S4fQ40Q4Vf5Q2:!#=</5!#=<1!#7?%!#=&+!#5HDOO4f5!#5H2gO4f1!xP1TQ4gf0!xP'T!xP'g!xP%h!#5%mTO2S4i!xEJT!vc,g01L6Q41!u_$1!vq'TQ3F!'ey$!vu$i2_1npB012_!xnhi!#5R,^O1S4j!#5USTQ4j!x~2g01LTQ44Q2`O2g01M4Q44O1O6!sZ-h!y?/O4!s$'!#=v/!#[m2RQ3wQ4L!s92zQ4P!#LK1!#<v-GQ!#;H-!#D\$O2eQ4Be!~l$DQ4G!yB01IQ4CfK!yB&1I!yB'C!yB%k!yBm!#>b+!#>S-UQ!#BP6lO2S4m!ymJ!sS$n!#34+ne!s@&1IO2!#3@hmQ4_!y@RlQ3v!#3@9lQ4k!y#'!s:&1I!s:-!#7b'EQ4Fg01M!&`k$fSfRfOfNfJfIfHQ!'vF%!&U:,PO2S4o!&U=/!sD$4o!&Lo&\Q39O!&M@%Q3!&}0%4pQ!'t<$!s]0!'t0'!t+'QO!&V@$!s8'gfRO!&Mp'g!t#+4pQ!'su:!&\+1jO3S4qfT!sl+4q!&[u71jO!'XU%!si'nfUO2S4rQ3!'\l'tfVO2S4s!t_'t!t_0!'qi,SQ1~fWO2S4tQ23Q!'n\$5fY!tT'f5!s`-f6O2O2S4uf1g01NoS4v!#7z/?O2S4w!#GZ>[!#N;$S4xO2S4yO3!'SH&FQ4wO1S4zg01OVS4{Q2Vg01P3S4|Q4j!sG$xO1S4}!#H=&~g01PPS50Q41Q1B!tW%O1Q3F!sz%O1Q41Q41g01Q5!t5+f!sI%f0O1!tK%4!&^F$3g01QR!&Qd$O3i2`1y!xl$`!s+$JS51Q4wQ4zQ2R!{i$zO2Q4y!wY&!t|$Q4|!se&2i2a1m!s_$!&Qp$_S52Q4jQ4}O2g01R5S53!tk%!u2&!s%$g01R[S54Q3F!s%&52g01S;S55Q44Q4j!tK'jO2S56Q4xQ4}!s:'}O2OBO<f;O4Q!v:$SbS57!wL9\!wL&58O1Q!&|r%FQ58O1O2Q!s[%1=fAO2S59!sH09O1S5:!u;$TGS5;!um%!wf&!t98^!t9'<O1S5=O2S5>!yr&Z!'\Z%!s7$!wf%!vg%5>O2S5?Q5>O!'PQ+5>Q2V!sO+5?Q2V!{n%!wD+!tU?_!#UK%!'%#$!w8'!#5c4A!&^RY!&rfH!&{Q'!&\\a!&t4$!#9>2!#9D1!#Pt-!s/%!+&v@5@O2S5A!&]XHd!wK$A!#Dp+!uP,!'p5P]Q1Sf0!&t'-!wi&!s?$1Q5@!#7G'5!',n$f!#6K,!'pI0f<f;f6O!t<%7i2b2z!s2%bi2c2H!s2%ci2d5cstr!#9|$di2e4cstr!s4$ei2f3RL!sA%fQ4ue!#?V%!'ia-5O3S5B!#5y+Q5B!#6\-26!#6\$e!u_$8!s+$9!&^E<!sF$!&^k$!&^?%!&k^,!&jT1!sF$YfNfEO6O9g01Ti!#[U+SfRfNfM!#;S-RfTfO!}d$VFS5!#\%%TO2!+/z2VfQf0O3Q!sI'Wf1!&_&&!#:M+RfYfTQ!+/0-mQ4rO!'qp8[O3Q1x!#<0%1O2!t%+[Q1rO3f!++[$zQ4!'??&}Q4t!sK+]!+&x$5Df0Q!#>f$29fZ!u?$Wa!wS$!&x-&Q2mO2S5E!ta'!+45R4Q!+3}&!|$?F!'rX%!'4h$l!&d}%Z!xm&2lg01X;S5G!zi'g01YH!tX7!tC%!+8v42S5H!t2$!s~4ZTS5I!{i,I!#@2$5J!sT+!sQ,[fS5K!sQ,!#Rx$S5L!sQ&!s$'!wv8aO!'vh2t!sp%2s!'ut%!x:,O2Q!#>6'59!#>+>]!#8K&MO2S5N!#>+'5:!#7[25MO1S5!#Oi%S5PQ!#=m>5!tF$5:!#;A%5:O2Q5NQ!#<R$5OO2Q!#<M6Q!#<H0Q!#<C'56Q5MQ5O!su'O!#<8%=O4Q5PQ57Q5<!#;L'5=!#;i-CO2S5Q!#;i/Q!#<3$!#;aE`!#:2+S5!#Dk&!#;['R!#;[2RO2S5SQ5R!#;[-R!#;[/S!#;[Pa!#;[22XQ2Zf0f>!'%w,7!#6N&!#6H$!#6B$!#69$!#61$!#6&%5Ee!#3H,`Q2kO3!#5Y80!#5Y8!+#0;\O3Q!'~iC]O3Q!'~J,5Df!'~J2_O3Q!'}x2`O3Q2q!u++aQ2!#4K%!'|[%bO3Q!'{_$2xQ2y!sO+eQ2z!sO$2|Q2}Q2[!#4C03n!x<+1SQ5F!s7&!s4$3m!#3E13mQ!#3@&5H!sP$!sD3!~^&5J!sD+!sA+!~N&5L!sA&!s$'S5T!vE8iO!+%G:!'$L'Af@O4S5U!y}%!#;?,5UO3!~k2S5VO2S5WO2Q2[Q5TQ5WQ4fQ11Q5Vf9Q2:!tG&9fhO3S5X!tJ,9O1!'Ry$S!&o3%!'|>/2S5YO2O2f5Q!#K%1IO2S5Z!#3{>e!#3{&[O2S5\!#K%-5ZO1S5]!#4'3[O1S5^!#4'&_!#4'CZQ5]!#34&]O2Q5\!#4'&^!#4'V[Q5^!su'^!#4'%EO4Q5_Q!#I8:f!u['`!#4'/`!#I80KO2S5a!sH0a!#4MKh!#4M-b!#4M2b!#4M2bO2S5cQ5b!#4M-b!#4M/c!#4MPi!#I&9!#I07!'$\D!#FO@h!#e~+2KQ3b!#ws$NO7S5d!'#LCO!#ID+!'>l;5d!+8RL!s+$!&}|7Sf2Q1uf0!&}A$Q!&zp%Sf!',Z'4!'/L$5O!#GL0!&}\?Q1vf?O1fEfFQ1q!s1$6f7O6!#8FF!#GF$!~82!#5F%!#4Q$!~#$!#Ze$3!#8p,hQ3l!#8p&R!s+$S!#8pB!s+$T!sLH1!sL7!'4K;0!'4K4!s+$!#H_80!#H_5GO6!#cP&i2g3EXT!sA$gi2h2RL!s2$h!sm'1!#Iz>^!#JH6!'<20i2E!sx%i!#JtBi2j2NC!s2$j!tLCi2k2A!wO%k!'';>l1D!xh$li2m3OUT!s3$mi2n2AL!s2$ni2o2FW!sp$oi2p2WM!s2$pi2q2M!vq%qi2r3AU!v^%ri2s3ER!tJ%si2t8ALLOCINJ!s8$ti2u2HP!s2$ui2v1!t%%vi2w2a!':O$wi2x4err!'}+$xi2y1!'}`$yi2z2m'!s2$z!s+$ai2{2L!'Bt${i2|2!$FP%|o").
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    apply (ZiCopyWalkPLem.rpres_of_munch' LB SP X W m1 m2); [exact MU| exact WM|]. clear MU WM.
    intros a Ha HC NX. induction FW as [|[lo' hi'] W HI FW IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    destruct HI as [H|[(H1 & H2)|(b & Hb & B1 & B2)]]; cbn [fst snd] in *.
    - intros Ha'. exact (NX (H a Ha')).
    - intros Ha'. destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b' HP ltac:(apply in_or_app; right; exact Hb'))
        as (R1 & R2 & R3 & R4 & R5).
      lia.
    - intros Ha'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP ltac:(apply in_or_app; left; exact Hb))
        as (R1 & R2 & R3 & R4 & R5).
      destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      assert (NE : blk_id b <> blk_id b').
      { intros E. apply (nodup_app_disj _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. apply in_map. exact Hb'. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)
                  ltac:(apply in_or_app; right; exact Hb') NE) as [D|D]; lia.
  Qed.
End F.

(** an 8-byte relro datum, untouched since the image (prelro_cells0) *)
Lemma ro_C8_pristine : forall (m : mem) a v, D17b.DP.Tr2.ArmStmtP.prelro_cells0 m -> image_bytes psegs a 8 = Some (le8 v) ->
  DP.RDriver_iface.PRELRO_LO <= a -> a + 8 <= DP.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. pose proof (P_zmisc.ro_CB_pristine m a 8 (le8 v) U I L H) as (_ & B).
  split; [cbn; tauto|]. cbn [cells_bytes cbytes] in B |- *. exact B.
Qed.

(** the same from the image's bytes as computed (their well-formedness proofs differ from le8's, their values not) *)
Lemma bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma ro_C8_pristine' : forall (m : mem) a v, D17b.DP.Tr2.ArmStmtP.prelro_cells0 m ->
  option_map (map bv_unsigned) (image_bytes psegs a 8) = Some (map bv_unsigned (le8 v)) ->
  DP.RDriver_iface.PRELRO_LO <= a -> a + 8 <= DP.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. destruct (image_bytes psegs a 8) as [bs|] eqn:E; cbn in I; [|discriminate I].
  injection I as I. apply ro_C8_pristine; [exact U| rewrite E; f_equal; apply bytes_eq_unsigned; exact I| exact L| exact H].
Qed.

(** strm->msg after `strm->msg = Z_NULL` *)
Lemma zs_msg0_msg : forall (m : mem) pv, rw_cells psegs m pv ZdInitRawP.zs_msg0 -> 0 <= pv ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H P0. apply ZdInitRepP.cell_rw8.
  - eapply ZdInitRepP.st_C8; [exact H | reflexivity | lia | reflexivity].
  - pose proof H as (_ & W). change (Z.of_nat (cells_size ZdInitRawP.zs_msg0)) with 112 in W.
    eapply ZdFrameP.wr_at_sub; [exact W | lia | lia | lia].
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
  Lemma obody_rp : forall st LB (m m' : mem) SP o k req, RHEAP st LB m -> rpres LB SP HookP.hook_X m m' -> obody m o k ->
    (forall q A b, o = Some (q, A, b) -> In (q, A, req) LB /\ HOOK_HDR + Z.of_nat k <= req) -> obody m' o k.
  Proof.
    intros st LB m m' SP [[[q A] b]|] k req HP RP H HB; cbn [obody] in *; [|exact I].
    destruct H as [H L]. split; [|exact L]. destruct (HB q A b eq_refl) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP IN) as (R1 & R2 & R3 & R4 & R5).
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. left. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi (b & Hb & H1 & H2). cbn [fst snd] in H1, H2.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP ltac:(apply in_or_app; left; exact IN))
      as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi [(b & Hb & H1 & H2)|HA]; cbn [fst snd] in *; [|unfold HOOK_HDR in *; lia].
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; unfold HOOK_HDR in *; lia.
  Qed.

  (** ranges inside distinct heap blocks are pairwise apart (ZdRepP.all_apart) *)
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
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IB (IN b' (or_introl eq_refl)) NE) as [D|D]; lia.
    - apply IH; [intros b'' Hb''; apply IN; right; exact Hb''| intros H; apply NI; right; exact H].
  Qed.

  Lemma all_apart_blocks : forall st L (m : mem) (xs : list (Z * Z)) (bs : list block),
    RHEAP st L m -> (forall b, In b bs -> In b L) -> List.NoDup (map blk_id bs) ->
    Forall2 (fun (x : Z * Z) (b0 : block) => blk_addr b0 <= fst x /\ fst x + snd x <= blk_addr b0 + blk_size b0) xs bs ->
    ZdRepP.all_apart xs.
  Proof.
    intros st L m xs bs HP IN ND F2. revert IN ND.
    induction F2 as [|[a k] b xs bs Hx F2 IH]; intros IN ND; cbn [ZdRepP.all_apart]; [exact I|].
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HI q A b eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd isnone oval] in *. split; [reflexivity| lia].
  Qed.
End O.

(** one 8- / 4-byte cell of a cell list, as its own cell list *)
Lemma sub_C8 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 8 <= sz ->
  rw_cells psegs m (A + o) [C8 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepP.cell_rw8.
  - eapply ZdInitRepP.st_C8; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameP.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma sub_C4 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 4 <= sz ->
  rw_cells psegs m (A + o) [C4 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepP.cell_rw4.
  - eapply ZdInitRepP.st_C4; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameP.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma di_s5_size : forall b pv st wr wb9 ml W P H B,
  Z.of_nat (cells_size (ZdInitRawP.di_s5 b pv st wr wb9 ml W P H B)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

(** the z_stream after the failure tail's msg store: strm->msg, and the four cells deflateEnd reads *)
Lemma zs_fail_parts : forall (m : mem) pv S, rw_cells psegs m pv (ZdInitRawP.zs_fail S) ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)]
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitLibP ()) [] "#$Mwp%1p%2p%3p%4p'2g002gS10g003JS11g003hS12Q!s%1g004MS13O1O1S14O1S15O1S16!s7%7O1S18O1g0052Q10Q11Q!sG%9O1S1:O1pB1000g009mS1;Q1;g00ANS1<g00=nS1=f2f1g01]6f0O1O4g01^HS1>Q1<Q1=f3f2g00CbS1?g00DBS1@g01GDS1Ag00g7S1BQ!s%~!s%Tg00gVO1!s$1S1C!s93!sI5D!sIC!s$3S1Eg01^aQ1:Q!s1$_@S1FQ1:g01>^S1GQ19g00dAS1HO2S1I!uEUE!tTD3O3O2S1JQ1?Q1@g00nGS1KQ1GQ18g00N>S1LQ!yl4!yo%N\S1M!s7'M!s%$6!t9>2O1S1N!t7%Q!t2'f!s>$!s;2Q!tB,M!t'-!s/+M!tZ1!s8%3!t9,S1O!tT;S1P!tW%Q!tB=2!tK1!s5/!s~>R!s~%S!s~4H!s?%T!s?'AQ1DQ!xW$Q1IQ1D!wH%Ug00FLS1VQ1@O1O3S1WO3S1XO3S1YO3S1ZO3S1[O3S1\O3O4g00PgS1]!|v,!t-'JQ!sk-^O4!sH'g00U8S1_f2g016RS1`g01__S1aQ1J!u:%bO2Q1\O4O2S1cO2g01`cS1d!sh&4f3!t2-!s/%!x>42!ud%eQ!u#%fO3S1gO3O4Q!tz+!sn$^O4S1h!s8'Q1_f3Q1bO2S1iQ1gO4S1jO2f0O3i205lemmapB0120g01aTS1k!uh%J!tP$[O5f0O2Q1cQ1>Q1j!t9-Q1i!ty-!v6,l!v6+4Q1_!sL$`Q1aQ1N!v$%mO2Q1f!v$%n!v$$c1S1op-0!s%%i211BpB1121Q1>g01clS1p!sB%!s7%dSS1qO4S1rQ1]g01e1S1s!sf+!sa%!#6[$S1tQ!sb'!sA%000!u@$!sw,Q1>O4S1uO4S1v!sw&`S1w!s_2!t]%Q1r!y7$^lS1xg01fRS1y!sM7>g01gE!t0%O2S1zQ1uQ1rQ!sT'!sK%Q1z!s+$qQ1dO8O8O7S1{!v\&5f4!x:&|g01h2S1}!ux+he!s1+i!zw$~Q1|!w>+5Q1_f4!xb%20!yf<3!yf$21!yf%22!ya15Q20Q1lO4S23!s~-!s<$mO2S24Q22O4S25!yc$;!yZ%Q1k!y0&NQ!zh%!yV&]Q1hQ1nO2Q1>Q25!t604!th&21!y^,!uC0!sI$!y[$2!~s%2Q1Z!yX$26O2Q!yS-!wo/!t2$!vl'6f5!vl%27Q!vg'Q1~Q27!uk/6Q1_f5!vX&8!uu&9!sC-Q28!uu&:!vm34!vm%;!vm$O4S2<!un%29!t-/!s^+2;!uc/S2=!t40:!uf';!uf%S2>!ui$S2?O2S2@!ul<u!t;$w!tD$!u]/9O4Q2<Q2@f0O;!wt/!wF$21Q1QQ1Y!wt-|!u2$3Q26O2!w|&?!u?0>!uw'Q!~\-2A!x#+!u?%>!~\'Q!~\$2BO2Q1Y!x&%C!x&J7f6!x&&D!uK1D!x&/7Q1_f6!x&&E!x&&F!sF1Q2E!x,&G!x,35!x,%H!w\1I!sc0G!w\'H!w\'J!w\&KO2S2L!x_&!tC$2I!tI/2JQ2AO4S2M!sw0JQ2BO2S2N!v2$S2OO2S2PO2S2Q!xPEF!v'1FO4Q2LQ2Q!s^CI!s^1IO4Q2KQ2P!y0%!y2/!xT%QQ1SQ1X!y2,27!{>,2=Q2CO2!y:+O!ul0!#3z'S!y:/R!y:+!u|%N!y:'S!y:%SO2Q1X!y:%T!y:J8f7!y:&U!uU1U!y:/8Q1_f7!y:&V!y:&W!sF1Q2V!y:&X!y:36!y:%Y!y:1Z!sf3X!y='Y!y='[!xl&\!sN0[!xl&]!xl&^O2S2_O2S2`!w/&!ti$!t/%2\!t5/2]Q2RO4S2a!sx0]Q2SO2S2b!v^$S2cO2S2dO2S2eO2S2f!ykEW!v\1WO4Q2`Q2f!s^CZ!s^1ZO4Q2_Q2e!s^C\!s^1\O4Q2^Q2d!zK'!zM/!yg%SQ1TQ1W!zM-DQ!}+22MQ2T!zS%!zU&c!v[0b!xG'T!zU/g!zU+!vk%b!zU'T!zU%hO2Q1W!zU%i!zUJ9f8!zU&j!u_1j!zU/9Q1_f8!zU&k!zU&l!sF1Q2k!zU&m!zU37!zU%n!uC/oO4S2p!si3m!zX'n!zX'q!zX&r!sQ3q!z[&s!z#&t!sD0s!z#&u!z#&vO2S2wO2S2xO2S2y!w`&!u:$!tU%!t0%2t!t6/2uQ!w<-!t$%uQ!w/0zO2S2{O2S2|O2S2}!{$El!w/1lO4Q2yQ2}!s^Cp!s^1pO4Q2xQ2|!s^Cr!s^1rO4Q2wQ2{!s^Ct!s^1tO4Q2vQ2z!{`,!{b/!zt%TQ1U!xT+!{g,UQ!#3372aQ2i!{m'!sQ&jQ!z44L!#NJ33!#N>/2~O2S3!#D;$!sd1Q30!se$5O1S31O2S32Q2o!sL52Q!sD%3!z'$!sD33!sD&4!z$$!sD34!sD&5!yA435!sA$!yA&!u\/!sK%:Q1_f9Q2~O2Q!#K\,!s=&1LQ1OO1S36O2g01jKS37f8Q1PQ1RQ1HO4O4O2f0!s[&;f:!}~$!t+,<Q1_f;!t+$S38!v;2<!tn$8!u1&9!}g3:!#TH$!#Fj-!s`19!s`&:!vO2!sD%:!sD&;!vO2!sD%;!sD&<!vO/!sA%<!vOA=Q1_f<!uI&=!uI2=!sh$=!t'&>!uI3;!uI=!s`%>!s`&?!uI2!sD%?!sD&@!uI2!sD%@!sD&A!uI/!sA%A!uI5!sd,>Q1_f=!xp4!s=&36O2Q37f<!xc;?Q1_f>!se/!t#'@Q1_Q1_f?!sC%!tl%B!v23>!v2=!sg$3B!s`&C!v22!sD%C!sD&D!v22!sD%D!sD&E!v2/!sA%E!v2?A!u1&@!u1/F!u13?!u1=!sg$3F!s`&G!u12!sD%G!sD&H!u12!sD%H!sD&I!u1/!sA%I!u13!sb,BQ1_fA!x;4!s=&!x;'@!x;;C!un&B!un,!uk3A!uk=D!sd%Q1_fC!sg-!u>%J!uz2!sS$3J!sD&K!uz2!sD%K!sD&L!uz/!sA%L!uz=E!tU,D!tU4M!tU2!sS$3M!sD&N!tU2!sD%N!sD&O!tU/!sA%O!tU1!s`,FQ1_fE!wO4!s=&!wO'D!wO;G!u:,F!u:2!u72H!sP+Q1_fG!sS3!u0%P!uN2!s[$3P!sD&Q!uN/!sA%Q!uN;I!t=0H!t=9R!t=2!s[$3R!sD&S!t=/!sA%S!t=/!s^,JQ1_fI!vc4!s=&!vc'H!vc;K!tz0J!tz7!tw2L!sX/Q1_fK!s[8!u>%T!u>/!s`$3T!u>9M!s}3L!s}>U!s}/!s`$3U!s},!s{,NQ1_fM!v;4!s=&!v;'L!v;;O!tb3N!tb<!t_/P!s]2Q1_fO!s`=!u--;Q1Vg00WAS3VO1g0019S3WQ!s3&XKQ1;f!uw$Xg00YGS3YQ1;!sB$\SS3Zg00ZIS3[!s;'[4S3\g00[SS3]Q3]g00\3S3^g00]7S3_Q1;g019DS3`!#s<$]b!tR$3O2S3ag00haS3!s9%LQ17O1S3cO2O3S3dg01k_S3eQ!sa$!s+1aQ!s[%2~O2O3!s3&!x#%fO3S3gQ!s-%hO4Q1xO7g00_nQ!u,&Q3^O2S3ig00`Pf0f2g00aBg00a\S3jg00b<S3kO2g00b\S3lQ!s;$c6f0f2O2Q3kO3dg00c!u,%Hf!#Sb$3mi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125!u7$l!sx$_f0Q3cO2S3n!xL,0!xL,S3o!s-&pO3pB1125f0fQO1i267__arith!t1$6!sx,P!sx$!su,P!yC2O3g01L6S3q!sW%!sM&Q!yj31;!z@&Sf0Q2AO4i271z!u9$7!#F,$Q!u2&rf0O6!sS&RQ3r!#6/%;Q1V!z+$Q!z4&Q3XQ!y{&Q3Z!wj,\Q!yg$Q3^Q!y]$!xi3!#J&/MQ14!#I},3s!yZ%tQ!yU,h!y%&u!y%&Q3iQ3m!wr%!wf%!w]%!wU9sO2S3v!~e$p!wC&w!wC-SO1!w83R!s[$!}X0R!}X7O3Q!w;1Q1_fS!~&8!wC+Uf0Q2RO!tz%7!#[q$S!ts&x!w>-TQ3x!#6Z%!w>y!#uu'!#NE/O1S3y!wH%z!wH-u!wH$!wEXyO2S3{!wE$w!vT&!wB+U!wB5T!sX$Q!#5w1T!#5w;!wJ7Q1_fU!#6Q<!wR+Wf0Q2g!wR+6!s^%!u$%|!wR-VQ3|!#7i%!wRl36!w+%}!w+$g!vyX6O2S3~Q3o!vq-W!vq5V!#:j$!v6%V!v6,!vY1fW!vP-!vA+Yf0!#F>2WO2O1S40!#[N,41!vc+D!sq%!tj$42!vc-XQ4!#G13V!#G12g00VfS4!#ri&YQ1_fX!#=83!s=&!t2%4Q37fW!#=;/S45fIQ1!$-A&YQ4!#rZ&40!#me,!#gZ&2gO3S46O3S47!#H^0!s`$41O4S48!tJ-!sv$`Q1aQ40!#]x%49Q47O4S4:O2O2g01lFS4;!#Yo$!#Z;$Q1qf0f1O2i281y!vL$8i291x!s1$9S4<g01lhS4!#qY&ZQ1_fY!u\&!#Rh3X!wL%?Q!u&3ZQ!sS+4?!#gi/4@!t$-!sL$!u:%?!u:'A!u:&BO2f0O7!#[]+!u~%0Q1QQ46O5Q1>Q4:!vE09!#`o$4C!vE09!#`l$4DQ46O4S4E!#G1$!#]H7!#|j/m^!sI+Q1qO4S4FO4S4G!tB$sQ1tQ1v!s2$!#|-94G!|_$Q!#{|9Q!#{o$4G!#{o84FQ!x&'Q4<Q4=O4!#{}%4HQ4@!#_8/4@O4S4IQ4B!wI0A!v-&J!w90A!v-&K!v-&LO2S4M!#zv0!vk$!#ot$2g!w2&E!w20!#TX&!w/-DQ2S!#E=%O2S4N!w+;!v`%!u<%4IQ4M!s5$J!u10K!t,/!u-%K!t,1OO!#dMB4J!vC1JO4Q4LQ4O!#xf2!uE$!#k3%!#bO&!#6d_d!#:T,}!#:TV!#C@$3~!#:J2Y!#6W4X!#Bx'4!#av$O3g01n<S4P!sH&Y!#B0$4Q!s6$!w''[Q1_fZ!#7<%!~51Y!#Us<[!#C=%!sn20!}}$CO1S4RO2S4S!x,/[!tk$SQ4R!x,+O2O2!#7R$!w-`!#B~-d!w-X!#Bq$n!w-3Z!w-5Y!#Bn'4Q!#:X&!w%+Z!#As$4T!w%0\Q1_f[!w%8Z!w%3S4U!s_5c!#U~%S4V!sC-!#CC%!sR+4S!vtq!#BR-t!vtX!#BH$v!vt3[!vt5Z!#BH'4T!vt4[!#A=$4W!vt0]Q1_f\!vt8[!zw=!s\'c!#Yq3!s@'s!#VF'!s=%!#Bv%!vu043Q!wn%!wW0!tz&!xp$X!sj$S4Y!we,W!sn$S4ZO2S4[O2f3!sn$VQ4[f9!s1$YQ4Zf7f5O4O4O4!v+$X!v+$f0O6i2:1H!vV$:!#A[%Z!u=%!sG'!sB,4>!s;4]Q48!s+$CQ4NO2O2e!#_O%45eO4i2;3H5!sS%;!sY%i2<3H80!s3$<!s9'=3H7!xa%=!s9'>3H64!s3$>!s9'?3_H0!vH$?!s+$<f1f0O2n211100001012!s/$0!sL%:!s+$=!sLH>!sLH;!sL'0!sL:i2@3H48!s3$@!syCi2A2_H!s2$A!sR?2!tM$!s+A!sv%B1S!s1$Bi2C2pv!s2$Ci2D1m!s1$Do").
Qed.

(** the replay's table after the outcome at tick i *)
Definition dgo (d : DS) (i : Z) (o : option (bptr * Z * list byte)) (req : Z) : DS :=
  match o with None => d | Some (q, _, _) => ZdInitHookP.d_grant d i q req end.
