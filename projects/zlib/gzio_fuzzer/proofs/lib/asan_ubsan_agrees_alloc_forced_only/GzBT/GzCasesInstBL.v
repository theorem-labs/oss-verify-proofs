(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_rep B.RT_artfacts B.RT_iclifts B.RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.GzContractsB GzB.GzReadContractsB GzB.GzLibContractsB GzB.I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzAW.GzCreditA GzBW.GzWriteContractsB GzAW.GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzZrdB GzBInst.GzZriBL GzBInst.GzFkA GzBInst.GzStackB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB GzBH.HarnessProP GzBH.HarnessDefsP GzBH.HarnessLoopP GzBH.HarnessVlaInstB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBH.HarnessCase1 GzBH.HarnessCase2 GzBH.HarnessCase3 GzBH.HarnessCase4 GzBH.HarnessCase8 GzBH.HarnessCase9 GzBH.HarnessCase10 GzBH.HarnessCase16 GzBH.HarnessCase17 GzBH.HarnessCase19 GzBH.HarnessCase21 GzBH.HarnessCaseP GzBH.HarnessCaseZ GzBH.HarnessCaseZE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInstP.HarnessLawsB GzBInstP.HarnessPotLawsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Zlib_iface B.Z_defl_iface B.Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzDAB.DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzCalleeTabB GzBInst.GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBT.GzApiInstWL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzCasesInstBL () := KReplay.lz_vm "#$pxC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzBH?HarnessVlaInstB7gA_stkv!t7o7GzBInst<GzCalleeTabB7cstackA!t7w7GzStkbB3xs!t-p1B:Zlib_iface8ZA_STACKK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!th$00I!srA0K!sr56VarMap1!t8$!sd'7Numbers7BinNums1Z00I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr01K!vV?!t:E3Op203!sk@2!sD=8positive!sKI3K!vYA1!w@<8B!v2&C!zO@CZ!sT$Checker_sound!tB25Logic2eq!z1/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!{A<4findC5!sE&6!|{%6BinInt1Z2le!~~q8RT!~|&RT!~|%I!t-n2Gz;GzContracts9gz_callee00K!t5~!t5,!|[F3!w3<3add!w4q<Z_defl!w8%=ZA_DEFL!#7;%!v-~!v-,!}hH1!ukq9Z_dresetA;ZA_DR!uf~!uf43!uAo5GzDAB;DAB_ParStmt@ZA_DPARAMS!uL~!uL44!t5~!t5-5!t5~!t5-6!t5~!t5-7!t5~!t5-8!t5~!t5-9!t5~!t5-:!t5~!t5-;!t5~!t5-<!t5~!t5-=!t5~!t5->!t5~!t5-?!t5~!t5-@!t5~!t5-A!t5~!t5-B!#A|n!#P4&8GzStackB6gz_xcA!#MtA2!#A2D2!#Cs}5gz_fn!#P035Peano2le00!#SPv5GzFkA5lv_pd!#IA;3nat!#AA-!sE7!#K]6;ZifyClasses;rew_iff_rev!sQB5mkrelI!t=@0!#E\;6of_nat!sF34Znat5Nat2Z6inj_leK!x:~!x:%1!t1~!t1&2!t1~!t1&3!t1~!t1&4!t1~!t1&5!t1~!t1&6!t1~!t1&7!t1~!t1&8!t1~!t1&9!t1~!t1&:!t1~!t1&;!t1~!t1&<!t1~!t1&=!t1~!t1&>!t1~!t1&?!t1~!t1&@!t1~!t1&A!t1~!t1&B!t1~!t1&C!t1~!t1&D!t1~!t1&E!t1~!t1&F!t1~!t1&G!t1~!t1&H!t1~!t1&I!t1~!t1&J!t1~!t1&K!t1~!t1&L!t1~!t1&M!t1~!t1&N!t1~!t1&O!t1~!t1&P!t1~!t1&Q!t1~!t1&R!t1~!t1&S!t1~!t1&T!t1~!t1&U!t1~!t1&V!$+KrT;GzApiInstWL>gA_gzputs_instC:!t:r=GzCasesInstBL:!s2+L6HKEPTF!uS~WL@!uS$fwrite!uU%!t<~L?!t<%lush!t;~!t;&!w~+c!t:$!#|^73and!#Y%=2l!tqtH<!$3>%LoopP8cases26P!#~L8or!#]sp!tO0DefsP:case_stmtA!#`Qn6GzInst4GzSt3GSt!u=q!t+/4gptr!#dSv6GzEnvB4gclA!u5}5gzops!t+|h!t+~t5gaddrC!wByZrdB4zrd!$9}o3GzI9IInstance4zriG!t,pLib6ImageA5bseg!w@p1B7Z_dimgA:ZA_ZCALLOC!t/y9!t/$FREE!xK~8dblocks!xO~7i!t1%C!~}}5genvA!t/~7gframe!t1~B8gclient!t2~B8clA_live!t2~:clA_!vL$s!u@~8cl_push!$GFq6RT_rep3RT!wM{ObsB7gnstep!t1p4GzBH8!#?;%B6cr_pcr!t/rAW6GzPotA7cr_potwC!#Af68eq_ind_r!#Hr~!#Hr0:case0!#J7~!#J75!tC$1!tC~!tC<2!tC~!tC<3!tC~!tC<4!tC~!tC<5!tC~!tC<6!tC~!tC<7!tC~!tC<8!tC~!tC<9!tC~!tC7;!~{$0!tD~!tD=2!tD~!tD=3!tD~!tD=4!tD~!tD=5!tD~!tD=6!tD~!tD=7!tD~!tD=8!tD~!tD=!#3+~!#3+;2!#3+~!#3+;21!tD~!tD=!#4J~!#4J;2!#4J~!#4J;2!#4J~!#4J;2!#4J$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesInstL.
Context {CE : Ceiling}.
Context {DS : Type}.
(** The variables of the walk-instance section of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA.v. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : Ceiling -> gptr -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : gptr -> Z).
(* the stack table: slot 2's callee budgets (GzCalleeTabB.cstackA) and GzStkbB's xsA *)
Local Notation cstack_of := cstackA.
Local Notation xs := xsA.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 crKP : Z).

Local Notation G := (gzst gptr DS gptr).
Local Notation GOPS := (@gzops CE DS gptr strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS gptr crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
                           IInstance.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The table's bounds (slot 2's GzStkbB; HarnessVlaInstB.gA_stkv at B = ZA_STACK) and the credit terms' signs. *)
Lemma STKB : forall fn, 0 <= STK fn /\ STK fn + 368 <= FUZZ_STACK_GZ.
Proof. exact gA_stkb_table. Qed.
Lemma STKV : forall fn, STK fn + 0x10200 <= FUZZ_STACK_GZ.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzCasesInstBL ()) [] "##Bfp%1p'2g0000g001YS10g003BS11g004bS12g006DS13g006dS14O1g007PS15Q!s3&80S16g008NS17!s8%lS18Q!s3&9JS19g009nS1:!s;':YS1;g00;8S1<Q1<g00;XS1=g00<8S1>Q17g00<cS1?!s1%=FS1@O2g00=dS1AQ!s>'>KS1Bg00>iS1CQ!s%Rg00?NS1DO1!s$,S1E!s3/F!s3/G!s,%HO2S1IO4g00@3S1JO7g00@SQ!uU&Q1=O2S1Kg00A5f0f2g00Agg00BAS1Lg00BaS1M!uB$CAQ!s8$C[f0f2O2Q1MO3dg00DGQ17Q1@f1O3O4S1Ni204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00DfS1OQ1@Q1HO2f0i237__arith!sI$3Q!sD&2O2eQ13!x<$Q!xD&Q16!uA&!x5%Q19!uT,;Q!wy$Q1=Q!wo$!wR%Q1BQ1GO1S1PO2S1QQ1AQ1IO4Q1JO7Q1KQ1N!u2%!t~%!tu%!tR$P!tp&!te+g00EBS1R!tj%S1Sg00FbS1TQ1T!sX$0f0O1!sD$f0!u1bI!tvMH!tv3Q12!tq'U!tf%g00HI!ti&!vsag00J0S1V!v~1FO1S1WO2Q1QO3S1X!u3Kg00JSS1YQ1WQ!wf%Z!w;6K0!u/'!uB&LY!uBhQ!u=3!}80N@S1[Q1[Q!}>1O1S1\O2S1]!uc$!wmMYQ1\!u[$!uX6Ne!uX2PI!uXp]Q1X!tzUZ!tz8R!wT3S_!tz,!z-,UF!wjyEO1S1^!z%&!uHP^!wD8!sA'RO2!uN2Vm!u8,S!s<+XT!s<7Z;!s<7[b!s<7]I!s<7_0!s<7`W!s<7b>!s<7ce!s<7eL!s<7g3!s<7hZ!s<7jA!s<'i241gn01124000B01!s$Ei251cpB0125g00kh!x5$!x~1g00mNQ17f1O2!#42Jml!so$DO2S1_!xt$_!xtBi264__x1!tZ$6!sd$Of0f0O2pB1126f!{=$1!y--1!#7t'ei271x!s`$7!#7~g!#3x5!s%$!#3v$C!s+'!s8+[!sA-!#4<1!s$9S1`O2!#93I`!#934`O2eO8o").
Qed.
Hypothesis CR_C : 0 <= crC.
Hypothesis CR_K : 0 <= crK.
Hypothesis CR_phi : forall d, 0 <= crphi d.

(** The table's live bound, by computation. *)
Lemma lv24_inst : forall fn, (lv_pd fn <= 24)%nat.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstBL ()) [] "##Y:p%1p%2p'2g00nOS10Q10g0102S11g010LS12f0O1g011lS13Q!s%gg012KS14O1O1S15!s,%6!s,%7!s,%8O1S19O1!s4%:O1S1;O1S1<O1S1=O1S1>O1S1?!sH%!s$'S1@O2f0g012jS1AQ11Q15Q1@O2g00DfS1Bg00>KS1Cg00>iS1Dg00?NS1E!sd%FQ1CQ1D!s%%g00N@S1GQ!sD'HO1S1I!s2%JO2S1Kg013US1Lg014:S1Mg008NS1NQ!v[$4YS1OQ1Bg0159S1P!tZ$Fg00AgS1QQ1NQ1FO2Q1@Q1JQ!s7&!s~$RO<g006DS1Sg006dS1TO1g007PS1UQ!s3&80S1VQ1N!s3%lS1W!s3'9JS1Xg009nS1Y!s;':YS1Zg00;8S1[Q1[g00;XS1\g00<8S1]Q1Ng00<cS1^!th'g00=dS1_Q!s9&!tj$`O4g00@3S1aO7g00@SQ!t3&Q1\O2S1bg00A5f0f2Q1Qg00BAS1cg00BaS1d!s{$CAQ!s8$C[f0f2O2Q1dO3dg00DG!tT%=FS1ef1O3O4S1fi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1Kf0i237__arith!s<$!sp$g!x~$2g015[O1!y,$eQ!s<-7>!s<,!yR%4!s5$Q1BQ1e!uv&hQ1LQ1M!v/$1Q!xN$Q1P!sQ$e!x3'e!xD,RO<Q1S!wz$Q!x&&Q!w}&Q!wx&Q1X!va,ZQ!wd$Q1\Q!wZ$!wB'!sy$_Q1`O4Q1aO7Q1bQ1!v1&!u}%!ut'hf0!ui,i!uS+8a!uS,!s<,:D!ui33Q14!s:&!uQ$C!{e$!us&j!us:!s['!sS'!u}%!s4%!v&u!s~,!v/Hj!v//k!uq+;g!uq,!s<,=J!s<7>m!v[7@P!s<7B3!s<7CV!s<7E9!s<7F\O!w[2?!wV0G!#4Q'!#4I'lO1S1m!s2%n!ws&o!ws:?Q1n!wi'n!wdun!w_Lo!w_/p!uu+H?!uu38!uu0mO1S1q!u[&r!u[:8Q1q!u['q!u[uq!u[Lr!u[/s!u[+Ib!u[39!xR3l!x=%t!u`&u!u`:9Q1t!u`'t!u`ut!u`Lu!u`/v!u`+KE!u`,!xS,Lh!s<,!v4,NK!s<,!sh,On!sR7QQ!s<7S4!t<7TW!w43>!w40DQ!|K'w!w4&x!w4:>Q1w!w4'w!w4uw!w4Lx!w4,!u]+V:!us7W]!us3@!us,J!uf&y!uf:!uU&!u^m`!uVJy!yd/z!uC+Y@!uC,!s<,Zc!uY3<!xN3GQ!#CP,{!s,%|!us&}!us:<Q1|!x['|!x[u|!x[L}!v'/~!um+\F!um,!s<,]i!s<7_L!vA3=!vA0GQ!v4&20!v4%21!v4:=Q20!v4&20!v4t!sy%!v4G21!v4-22!u`+`o!u`+!s<-bR!uv3:!uv0IO1S23!uq&4!uq::Q23!uq'3!uqu3!uqL4!~\6d5!uX36!uX0lO1S25!uX&6!uX:6Q25!uX'5!uXu5!uXL6!xK/7!u[+eX!u[3;!{,3H!{,%8!u`&9!u`:;Q28!u`'8!u`u8!u`L9!x:6g;!u]37!u]0HO1S2:!uX&;!uX:7Q2:!uX':!uXu:!uXL;!uX6h^!uX+!xM-jA!un,!#HM+kd!s<,!#Nm+mG!sR7nj!s<'i241gn01124000V01!s$mi252fnpB0125o").
Qed.

(** The potential's facts (GzBInstP/HarnessPotLawsB, GzAW/GzPotA). *)
Lemma hpot0_inst : forall (s : GSt) (m : mem) (file : Z) (r : option G),
  gzf bsegs gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks s m file r -> api_ok r -> 0 <= HPOT r.
Proof. intros s m file r H A. eapply (hpot0_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_back_inst : forall (s : GSt) (m : mem) (file : Z) (f : option G),
  gzf bsegs gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks s m file f -> api_ok f ->
  HPOT f <= cr_backo crC crK crphi f.
Proof. intros s m file f H A. eapply (hpot_back_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_keep_inst : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> HPOT f1 <= HPOT f0.
Proof. exact (pot_keep_le crC crK crphi). Qed.
(** The credit rows (table). *)
Hypothesis CR_PUTS_A : forall (f : option G) (n : Z), 0 <= n <= 16 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso crC crK crphi crPHI0 (cr_pcr FGz_init) f n + cr_pcr FGz_error <= HPOT f + cr_pcr FGzputs.
Hypothesis CR_FWRITE_A : forall (f : option G) (n : Z), 0 <= n <= 256 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso crC crK crphi crPHI0 (cr_pcr FGz_init) f n + cr_pcr FGz_error <= HPOT f + cr_pcr FGzfwrite.
Hypothesis CR_SEEK_A : cr_pcr FGzrewind + (crC + crK) * 256 <= cr_pcr FGzseek.
Hypothesis CR_SETP_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_pcr FGz_init) f + crKP + cr_pcr FGz_error <= HPOT f + cr_pcr FGzsetparams.
Hypothesis CR_FLUSH_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_pcr FGz_init) f + cr_pcr FGz_error <= HPOT f + cr_pcr FGzflush.
Hypothesis CR_PUTC_A : forall f : option G, gz_room f 1 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_pcr FGz_init) f + crC + 1 + cr_pcr FGz_error <= HPOT f + cr_pcr FGzputc.
Hypothesis CR_CLOSE_A : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_pcr crC crK crphi crPHI0 f <= HPOT f + cr_pcr FGzclose.

(** The write side's callees at the instance (GzAT/GzApiInstWL gives gzputs, gzfwrite, gzflush and gzputc from them):
    gz_write, gz_zero, gz_comp (proofs with premises), gzputc's kept-frame law, PHI0's sign. *)
Hypothesis CR_PHI0 : 0 <= crPHI0.
Hypothesis HINIT : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi crPHI0.
Hypothesis HCOMP2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HERR : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
(** gzputc's kept-frame law (fix (B)'s form: `0 <= f` on the shadow case only): the frame-byte case from gframeA's
    kept cells, the shadow case from HarnessLawsB.gA_frame_fframe. *)
Lemma HKEPTF : forall c s s' m m' sp X f k (x : word), gframeA c s s' m m' sp X -> In (f, k) (clA_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Proof.
  intros c s s' m m' sp X f k x Hfr Hin [Hx | (Hf & Hx)] Ho.
  - destruct Hfr as (F & _).
    pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
    assert (Hk : keptA c (bv_unsigned sp) (bv_unsigned x))
      by (right; right; right; left; exists f, k; split; [exact Hin | exact Hx]).
    destruct (F (bv_unsigned x) ltac:(lia) Hk Ho) as [E _].
    rewrite wa_unsigned_idA in E. exact E.
  - exact (gA_frame_fframe c s s' m m' sp X f k x Hfr Hin Hf (or_intror Hx) Ho).
Qed.
(** The remaining API statements at the instance (read side: lps-gzio-model's GzAT/GzApiInstRL; gzsetparams and
    gzclose open). *)
Hypothesis GZSP : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL
  IInstance.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0 crKP.
Hypothesis GZCLOSE : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis GZREAD : gzread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZS : gzseek_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi.
Hypothesis GZGETS : gzgets_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZB : gzbuffer_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZERROR : gzerror_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZFREAD : gzfread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZUNGETC : gzungetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZTELL : gztell_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZEOF : gzeof_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZOFFSET : gzoffset_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZREWIND : gzrewind_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZCLEARERR : gzclearerr_stmtA GOPS gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC : gzgetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC_ : gzgetc__stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZDIRECT : gzdirect_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
(** Case 11 (gzprintf): slot 2. *)
Hypothesis CASE11 : CS 11.

(** The kit's premises, as fuzz_walk_inst (projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsWalkA.v) fills them. *)
Local Ltac kfill0 :=
  first [ exact STKB | exact STKV | exact HKEPTF
        | exact rta_art_facts | exact gA_nstep_obs | exact (fun _ _ _ _ => eq_refl) | exact (fun _ _ => eq_refl)
        | exact gA_env_laws | exact gA_client_laws | exact gA_cl_push_laws | exact gA_client_sub
        | (eapply gA_law_A_keep; exact rta_art_facts) | (eapply gA_law_fdropA; exact rta_art_facts)
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zriL_keep | exact gA_rd_env | exact gA_wr_env
        | exact rta_asan_memset | exact rta_asan_memcpy | exact rta_alloca_poison | exact rta_allocas_unpoison
        | exact credit_budget_pcr | exact (gA_vla_open_z gnstepA obsF emit) | exact (gA_vla_open_na gnstepA obsF emit)
        | exact (gA_vla_close_a gnstepA obsF emit) | exact gA_cframe
        | exact lv24_inst | exact hpot0_inst | exact hpot_back_inst | exact hpot_keep_inst
        | eassumption | (intros; lia) | reflexivity ].

Local Ltac show_rest0 := try kfill0; match goal with |- ?g => fail 0 "UNFILLED:" g end.

(** The write side's API statements at the instance (GzAT/GzApiInstWL). *)
Lemma gzputs_l : gzputs_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z_chk (kr_t_GzCasesInstBL ()) [] "##&`g020Mp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Yg003Bp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG&HERRg0229p,5HINITp,6HCOMP2p,6HZERO2OXo").
Qed.
Lemma gzfwrite_l : gzfwrite_stmtA GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstBL ()) [] "##&`g023jp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Yg003Bp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG&HERRg0229p,5HINITp,6HCOMP2p,6HZERO2OXo").
Qed.
Lemma gzflush_l : gzflush_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstBL ()) [] "##&Qg025Xp,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Yg003Bp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG%5HZEROp,5HCOMPp,4HERROVo").
Qed.
Lemma gzputc_l : gzputc_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriL d_tin d_tout i_tin i_tout DBL IInstance.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstBL ()) [] "##&hg027Ep,2CEp,2DSp,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i!sN%5gfuelp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinv!t'$tinp,6d_tou!sl%!s7%i!s7$g001Yg003Bp,3crC!s+$Kp,5crphip,6crPHI0p,4CR_C!s,%Kp,6CR_!sF$7CR_!sG%5HZEROp,4HERRg0229p,5HINITp,6HCOMP2p,6!sK$2OYo").
Qed.

Local Ltac kfill := first [ kfill0 | exact gzputs_l | exact gzfwrite_l | exact gzflush_l | exact gzputc_l ].
Local Ltac show_rest := try kfill; match goal with |- ?g => fail 0 "UNFILLED:" g end.

Lemma case0_inst : CS 0.
Proof. eapply HarnessCaseP.case0A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case1_inst : CS 1.
Proof.
  eapply HarnessCase1.case1A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd)
    (C := crC) (K := crK) (phi := crphi) (PHI0 := crPHI0); show_rest.
Qed.
Lemma case2_inst : CS 2.
Proof.
  eapply HarnessCase2.case2A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd)
    (C := crC) (K := crK) (phi := crphi) (PHI0 := crPHI0); show_rest.
Qed.
Lemma case3_inst : CS 3.
Proof. eapply HarnessCase3.case3A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case4_inst : CS 4.
Proof. eapply HarnessCase4.case4A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case5_inst : CS 5.
Proof. eapply HarnessCaseP.case5A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case6_inst : CS 6.
Proof. eapply HarnessCaseP.case6A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case7_inst : CS 7.
Proof. eapply HarnessCaseP.case7A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case8_inst : CS 8.
Proof. eapply HarnessCase8.case8A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case9_inst : CS 9.
Proof.
  eapply HarnessCase9.case9A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd)
    (crKP := crKP); show_rest.
Qed.
Lemma case10_inst : CS 10.
Proof.
  eapply HarnessCase10.case10A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd);
    show_rest.
Qed.
Lemma case12_inst : CS 12.
Proof. eapply HarnessCaseP.case12A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case13_inst : CS 13.
Proof. eapply HarnessCaseP.case13A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case14_inst : CS 14.
Proof. eapply HarnessCaseP.case14A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case15_inst : CS 15.
Proof. eapply HarnessCaseP.case15A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case16_inst : CS 16.
Proof. eapply HarnessCase16.case16A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case17_inst : CS 17.
Proof. eapply HarnessCase17.case17A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case18_inst : CS 18.
Proof. eapply HarnessCaseP.case18A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case19_inst : CS 19.
Proof. eapply HarnessCase19.case19A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case20_inst : CS 20.
Proof. eapply HarnessCaseP.case20A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case21_inst : CS 21.
Proof.
  eapply HarnessCase21.case21A with (wr_ok := wr_ok) (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd);
    show_rest.
Qed.
Lemma case22_inst : CS 22.
Proof. eapply HarnessCaseZ.case22A; show_rest. Qed.
Lemma case23_inst : CS 23.
Proof. eapply HarnessCaseZ.case23A; show_rest. Qed.
Lemma case24_inst : CS 24.
Proof. eapply HarnessCaseZ.case24A; show_rest. Qed.
Lemma case25_inst : CS 25.
Proof. eapply HarnessCaseZE.case25A; show_rest. Qed.

(** CASES of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/HarnessWalkF.v at the instance. *)
Theorem gA_cases_inst : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzCasesInstBL ()) [] "#%V9p%1p'2g008NS10g0291S11g00DfS12g00=FS13f0O2g029LS14f0g00>KS15g00>iS16g00N@S17Q16Q17g00?NS18O1O1S19O1S1:!s2%;O2O2S1<g029hf1!s{&;OS1=g00CAS1>Q10f1Q13O3Q1=Q!s6+5Q!sv$!s;46Q!t6'?!sC57!sC+@!s`8!sc,AO1S1B!sh8!sK,CO1S1D!sK5!uX$E!sc8!tP,FO1S1G!tU8!tK$HO1S1I!sk8!sF$JO1S1K!sf8!tf$LO1S1M!sf8!sF$NO1S1O!sf8!u6$PO1S1Q!sF5:O1S1R!s^8F!uP%S!tC8!sC&T!s`8H!sC%U!s`8!sC&V!s`8J!sC%W!s`8!sC&X!s`8L!sC%Y!s`8!sC&Z!s`8N!sC%[!s`8!sC&\!s`8P!sC%]O3!s]3!s@&^O3O2!s$S!t7,2!|722!t,$!|722Q!|&12Q!{u12Q!{`12Q!{K12Q!{C12Q!{-12Q!zv12Q!zf12Q!zV12Q!zF12Q!z612Q!z-12Q!yy12Q!yl12Q!y_12Q!yR12Q!yE12Q!y812Q!y'12Q!xv12Q!xi12Q!x\12Q!xO-2Q!xBWg02;iS1_g02=RS1`g02?0S1ap,2DSQ1ag02@MS1bg02Aop,2CE!s@'p,8strerrorp,9vsnprintfp,7d_init2!sT$O1p,9d_deflate!sC$resetp,8d_paramsp,5d_end!sV+7i!sg3i_in!sg'i!sg'5i!s\-O>S1cg02CMS1dp,4emitO1p,5gfuelg02DkS1eg02FI!u7'Q1ep,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinvO:S1fg02Gig02IHg02Jeg02LF!sj%O5S1g!u:$tinp,6d_tou!tm%!s7%i!s7$g02Mf!vZ,!tA:O7S1hg02OJS1iQ1aO1g02PlS1jg02RMS1kg02T0S1lg02UTS1mg02W8S1ng02X^S1og02ZBS1pg02[[S1qg02]>S1rg02^_Q!xG,p,3crC!s+$Kp,5crphiO6S1sf3OLf0!yk&3!~E$g02`?S1tQ10Q13!s+$<Q1_Q1`!sw-Q1bQ1cQ!wD6Q1eQ1fQ!vDGQ1hQ!uo&Q1jQ1kQ1lQ1mQ1nQ1oQ1pQ1qQ1rQ1sf1OLi203HcspB1120i212cspB0121S1uQ11Q12!t|$3O2Q14!s1$;!{Y&`]!sO$0f4f0f3O7i221H!s9$2f0O1!|p,3!#5,63!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,13!#5,-3!#5,W!ss,4!x074!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x0/4!x0V!#3d~!#3dF5!#5Z,5!yX/!#5Z$!s6%Q!#3m/!sJ&!#3r$!sG'!#3w&bR!#3w%6f0f5O7!#3r65!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS25!zS/5!zSX!sq'6!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq/6!wqT!#3D~!#3DF7!#3D,7!yA&!#3?$?!#3:0?!#35%?!#30+dG!#30%8f0f7!#3087!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,27!z,/7!z,V!so'8!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_/8!w_R!~d~!~dH9!~d-9!y/&!~d%@!~d1@!~d&@!~d,f<!~d&:f0f9!~d99!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys29!ys/9!ysT!sm':!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM/:!wMP!~@~!~@H;!~@-;!xu&!~@%B!~@1B!~@&B!~@,h1!~@&<f0f;!~@9;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya2;!ya/;!yaR!sk'<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;/<!w;N!}t~!}tH=!}t-=!xc&!}t%D!}t1D!}t&D!}t,if!}t&>f0f=!}t9=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO2=!yO/=!yOP!si'>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%/>!w%L!}P~!}PH?!}P-?!xQ&!}P%E!}P1E!}P&E!}P,k[!}P&@f0f?!}P9?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=2?!y=/?!y=N!sg'@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo/@!voJ!}+~!}+HA!}+-A!x?&!}+%G!}+1G!}+&G!}+,mP!}+&Bf0fA!}+9A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'2A!y'/A!y'L!se'B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]/B!v]H!|`~!|`HC!|`-C!x,&!|`%I!|`1I!|`&I!|`,oE!|`&Df0fC!|`9C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq2C!xq/C!xqJ!sc'D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK/D!vKF!|<~!|<HE!|<-E!ws&!|<%K!|<1K!|<&K!|<+31:!|<&Ff0fE!|<9E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_2E!x_/E!x_H!sa'F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v9/F!v9D!{p~!{pHG!{p-G!wa&!{p%M!{p1M!{p&M!{p,2o!{p&Hf0fG!{p9G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM2G!xM/G!xMF!s_'H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#/H!v#B!{L~!{LHI!{L-I!wO&!{L%O!{L1O!{L&O!{L&p,6CASE1!#j`&Jf0fI!{P9I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?2I!x?/I!x?D!s]'J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um/J!um@!{+~!{+HK!{+-K!w=&!{+%Q!{+1Q!{+&Q!#7R+4e!{$&Lf0fK!{$9K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%2K!x%/K!x%B!s['L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[/L!u[>!z\~!z\HM!z\-M!w'&!z\%R!z\1R!z\&R!z\,6!#dx&Nf0fM!z\9M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo2M!wo/M!wo@!sY'N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI/N!uI<!z8~!z8HO!z8-O!vq&!z8%S!z81S!z8&S!z8,8Q!z8&Pf0fO!z89O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]2O!w]/O!w]>!sW'P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u7/P!u7:!yl~!ylHQ!yl-Q!v_&!yl%T!yl1T!yl&T!yl,:!$G@&Rf0fQ!yl9Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK2Q!wK/Q!wK<!sU'R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}/R!t}8!yH~!yHHS!yH-S!vM&!yH%U!yH1U!yH&U!yH,<=!yH&Tf0fS!yH9S!w92S!w92S!w92S!w92S!w92S!w92S!w92S!w9/S!w9:!sS'T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk/T!tk6!x|~!x|HU!x|-U!v;&!x|%V!x|1V!x|&V!x|,>3!x|&Vf0fU!x|9U!w#2U!w#2U!w#2U!w#2U!w#2U!w#2U!w#/U!w#8!sQ'V!tY2V!tY2V!tY2V!tY2V!tY2V!tY2V!tY/V!tY4!xX~!xXHW!xX-W!v%&!xX%W!xX1W!xX&W!xX,?i!xX&Xf0fW!xX9W!vm2W!vm2W!vm2W!vm2W!vm2W!vm/W!vm6!sO'X!tG2X!tG2X!tG2X!tG2X!tG2X!tG/X!tG2!x4~!x4HY!x4-Y!uo&!x4%X!x41X!x4&X!x4,A_!x4&Zf0fY!x49Y!v[2Y!v[2Y!v[2Y!v[2Y!v[/Y!v[4!sM'Z!t52Z!t52Z!t52Z!t52Z!t5/Z!t50!wh~!whH[!wh-[!u]&!wh%Y!wh1Y!wh&Y!wh,CU!wh&\f0f[!wh9[!vI2[!vI2[!vI2[!vI/[!vI2!sK'\!s{2\!s{2\!s{2\!s{/\!s{-!wD~!wDH]!wD-]!uK&!wD%Z!wD1Z!wD&Z!wD,EK!wD&^f0f]!wD9]!v72]!v72]!v7/]!v70!sI'^!si2^!si2^!si/^!si+!vx~!vxH_!vx-_!u9&!vx%[!vx1[!vx&[!vx,GA!vx&`f0f_!vx9_!u}2_!u}/_!u}-!sG'`!sW2`!sW/`!sW&!vT~!vTHa!vT-a!u#&!vT%\!vT1\!vT&\!vT,I!vF%0fbf0fa!vT9a!uk/a!uk+!sE'b!sE/b!sE$!v0~!v0Hc!v0-c!tm&!v0%]!v01]!v0&]!v0,Jm!v0&df0fc!v01!sw'^!sw,^!sw1^!sw&^!sw,Lc!sw;n2001000010211000!s'$!sFp1!sF~!sF~!sF~!sF~!sF~!sF~!sF~!sFXi231opB212!#Ob%!s+$1o").
Qed.

End CasesInstL.
