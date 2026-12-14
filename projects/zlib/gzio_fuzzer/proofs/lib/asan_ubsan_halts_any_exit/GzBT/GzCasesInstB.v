(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessLoopP HarnessVlaInstB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require HarnessCase1 HarnessCase2 HarnessCase3 HarnessCase4 HarnessCase8
  HarnessCase9 HarnessCase10 HarnessCase16 HarnessCase17 HarnessCase19 HarnessCase21 HarnessCaseP HarnessCaseZ
  HarnessCaseZE.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require Import HarnessLawsB HarnessPotLawsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Zlib_iface Z_defl_iface Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzCalleeTabB GzStkbB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzCasesInstB () := KReplay.lz_vm "#$;nI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz;GzContracts5gz_fn00I47Corelib4Init5Peano2le00C!tAd7GzBInst5GzFkA5lv_pdK!t>19Datatypes3nat02!sEA1C46Stdlib9micromega;ZifyClasses;rew_iff_revC5!sQ&6ZArith6BinInt1Z2le!t4,7Numbers7BinNums1Z!tR/!sD38positive!sKI3!sKG!uJC5mkrelI!v6@!x4-!uG60!v%<6of_nat!sF34Znat5Nat2Z6inj_!vO/!y<%Logic2eq01!ww<4list01I!uT5:ZM!u_,!t?$!yt$!zJ4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!zl/!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1I!zW;0!tZA=!tZ0C!yQ<4find!#35?1K!#7Ay!t#|2!t#{3!t#{4!t#{5!t#{6!t#{7!t#{8!t#{9!t#{:!t#{;!t#{<!t#{=!t#{>!t#{?!t#{@!t#{A!t#{B!t#{C!t#{D!t#{E!t#{F!t#{G!t#{H!t#{I!t#{J!t#{K!t#{L!t#{M!t#{N!t#{O!t#{P!t#{Q!t#{R!t#{S!t#{T!t#{U!t#{V!#Nw73and!#WU=2lt!#]'d4GzBH<HarnessLoopP8cases26P!#P[8or!#^Jf!tE0DefsP:case_stmtA!#`ld6GzInst4GzSt3GSt!u%g!sz/4gptr!tue3GzI6IRealS6istate00!s|e!#bF&6GzEnvB4gclA!uws5gzops!szrh!szvgaddrC!vroZrdB4zrdA!s|riB4zri!s|sdB8dblocks!t$f!zn-7i!s|%C!zms5genvA!s}t7gframe!t#u8gclient!t$vclA_live!t$t:clA_!v-$s!u+w_push!v-f1B6RT_rep3RT!v}qObsB7gnstep!t#f4GzBH8!#:k%B6cr_pcr!s}hAW6GzPotA7cr_potwC!#=&68eq_ind_rC:!uAgT<GzCasesInstB9!s1+:case0_inst!t7~!t7'1!t7~!t702!t7~!t703!t7~!t704!t7~!t705!t7~!t706!t7~!t707!t7~!t708!t7~!t709!t7~!t7';!}g$0!t8~!t812!t8~!t813!t8~!t814!t8~!t815!t8~!t816!t8~!t817!t8~!t818!t8~!t81!}p~!}p12!}p~!}p121!t8~!t81!#3&~!#3&/2!#3&~!#3&/2!#3&~!#3&/2!#3&$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CasesInst.
Context {CE : Ceiling}.
Context {DS : Type}.
(** GzHaltsWalkB's WalkInst variables. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(* the stack table: GzBInst/GzCalleeTabB.cstackA and GzStkbB's xsA *)
Local Notation cstack_of := cstackA.
Local Notation xs := xsA.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 crKP : Z).

Local Notation G := (gzst gptr DS (IRealS.istate gptr)).
Local Notation GOPS := (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE)
                          (i_init2 CE) i_inflate i_reset (i_end CE)).
Local Notation ZRD := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation STK := (gstkA cstack_of xs).
Local Notation HPOT := (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi).
Local Notation CS cs := (case_stmtA GOPS (hzops emit) gfuel gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
                           IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepA cr_pcr HPOT cs).

(** The table's bounds (GzStkbB; HarnessVlaInstB.gA_stkv at B = ZA_STACK) and the credit terms' signs. *)
Lemma STKB : forall fn, 0 <= STK fn /\ STK fn + 368 <= FUZZ_STACK_GZ.
Proof. exact gA_stkb_table. Qed.
Lemma STKV : forall fn, STK fn + 0x10200 <= FUZZ_STACK_GZ.
Proof.
  apply (gA_stkv cstackA xsA ZA_STACK);
    first [ (unfold ZA_STACK; lia)
          | (unfold RT_STACK, ZA_STACK; lia)
          | (intros c; destruct c; cbn [cstackA];
             unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, ZA_DR_STACK, ZA_STACK, RT_STACK; lia)
          | (intros x; unfold xsA; lia) ].
Qed.
Hypothesis CR_C : 0 <= crC.
Hypothesis CR_K : 0 <= crK.
Hypothesis CR_phi : forall d, 0 <= crphi d.

(** The table's live bound, by computation. *)
Lemma lv24_inst : forall fn, (lv_pd fn <= 24)%nat.
Proof. ltac2:(KReplay.run1z (kr_t_GzCasesInstB ()) [] "##Y:p%1p%2p'2g0000S10Q10g001IS11g001cS12f0O1g0039S13Q!s%gg003XS14O1O1S15!s,%6!s,%7!s,%8O1S19O1!s4%:O1S1;O1S1<O1S1=O1S1>O1S1?!sH%!s$'S1@O2f0g0047S1AQ11Q15Q1@O2g004bS1Bg005>S1Cg005\S1Dg006AS1E!sd%FQ1CQ1D!s%%g006fS1GQ!sD'HO1S1I!s2%JO2S1Kg007KS1Lg0080S1Mg008OS1NQ!v[$8mS1OQ!tB$9MS1P!tZ$Fg009oS1QQ1NQ1FO2Q1@Q1JQ!s7&!s~$RO<g00:IS1Sg00:iS1T!wH$;US1UQ!s3&<5S1VQ1N!s3%SS1W!s3'=1S1Xg00=US1Y!s;'>@S1Zg00>_S1[Q1[g00??S1\g00?_S1]Q1Ng00@JS1^!th'g00@mS1_Q!s9&!tj$`O4g00ATS1aO7g00B4Q!t3&Q1\O2S1bg00BVf0f2Q1Qg00CHS1cg00ChS1d!s{$DHQ!s8$Dbf0f2O2Q1dO3dg00EN!tT%EmS1ef1O3O4S1fi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1Kf0i237__arith!s<$!sp$g!x~$2g00FKO1!y,$eQ!s<-Gd!s<,!yR%4!s5$Q1BQ1e!uv&hQ1LQ1M!v/$1Q!xN$Q1P!sQ$e!x3'e!xD,RO<Q1S!wz$Q!x&&Q!w}&Q!wx&Q1X!va,ZQ!wd$Q1\Q!wZ$!wB'!sy$_Q1`O4Q1aO7Q1bQ1!v1&!u}%!ut'hf0!ui,i!uS+I=!uS,!s<,JV!ui33Q14!s:&!uQ$C!{e$!us&j!us:!s['!sS'!u}%!s4%!v&u!s~,!v/Hj!v//k!uq+Ko!uq,!s<,MH!s<7Na!v[7P:!s<7QS!s<7Rl!s<7TE!s<7U^O!w[2?!wV0G!#4Q'!#4I'lO1S1m!s2%n!ws&o!ws:?Q1n!wi'n!wdun!w_Lo!w_/p!uu+W7!uu38!uu0mO1S1q!u[&r!u[:8Q1q!u['q!u[uq!u[Lr!u[/s!u[+XP!u[39!xR3l!x=%t!u`&u!u`:9Q1t!u`'t!u`ut!u`Lu!u`/v!u`+Yi!u`,!xS,[B!s<,!v4,\[!s<,!sh,^4!sR7_M!s<7`f!t<7b?!w43>!w40DQ!|K'w!w4&x!w4:>Q1w!w4'w!w4uw!w4Lx!w4,!u]+cX!us7e1!us3@!us,J!uf&y!uf:!uU&!u^m`!uVJy!yd/z!uC+fJ!uC,!s<,gc!uY3<!xN3GQ!#CP,{!s,%|!us&}!us:<Q1|!x['|!x[u|!x[L}!v'/~!um+i<!um,!s<,jU!s<7kn!vA3=!vA0GQ!v4&20!v4%21!v4:=Q20!v4&20!v4t!sy%!v4G21!v4-22!u`+mG!u`+!s<-n`!uv3:!uv0IO1S23!uq&4!uq::Q23!uq'3!uqu3!uqL4!~\5109!uX36!uX0lO1S25!uX&6!uX:6Q25!uX'5!uXu5!uXL6!xK/7!u[+1R!u[3;!{,3H!{,%8!u`&9!u`:;Q28!u`'8!u`u8!u`L9!x:62k!u]37!u]0HO1S2:!uX&;!uX:7Q2:!uX':!uXu:!uXL;!uX64D!uX+!xM-5]!un,!#HM'176!s<,!#Nm'18O!sR79h!s<'i241gn01124000V01!s$mi252fnpB0125o").
Qed.

Lemma hpot0_inst : forall (s : GSt) (m : mem) (file : Z) (r : option G),
  gzf bsegs gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks s m file r -> api_ok r -> 0 <= HPOT r.
Proof. intros s m file r H A. eapply (hpot0_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_back_inst : forall (s : GSt) (m : mem) (file : Z) (f : option G),
  gzf bsegs gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks s m file f -> api_ok f ->
  HPOT f <= cr_backo crC crK crphi f.
Proof. intros s m file f H A. eapply (hpot_back_potw crC crK crphi CR_C CR_K CR_phi); [exact H | exact A]. Qed.

Lemma hpot_keep_inst : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> HPOT f1 <= HPOT f0.
Proof. exact (pot_keep_le crC crK crphi). Qed.
(** The credit rows. *)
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

(** The write side's callees at the instance (GzBT/GzApiInstW gives gzputs, gzfwrite, gzflush and gzputc from them). *)
Hypothesis CR_PHI0 : 0 <= crPHI0.
Hypothesis HINIT : gz_init_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crphi crPHI0.
Hypothesis HCOMP2 : gz_comp_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO2 : gz_zero_stmt2A GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr crC crK crphi.
Hypothesis HZERO : gz_zero_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HCOMP : gz_comp_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis HERR : gz_error_stmtA GOPS gpcA STK gaddr genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
(** gzputc's kept-frame law: both cases from gframeA's kept bytes (B's keptA has the fake frames' shadow). *)
Lemma HKEPTF : forall c s s' m m' sp X f k (x : word), gframeA c s s' m m' sp X -> In (f, k) (clA_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Proof.
  intros c s s' m m' sp X f k x Hfr Hin Hx Ho.
  destruct Hfr as (F & _).
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  assert (Hk : keptA c (bv_unsigned sp) (bv_unsigned x)).
  { destruct Hx as [Hx | (Hf & Hx)].
    - right; right; right; left. exists f, k. split; [exact Hin | exact Hx].
    - right; right; right; right. exists f, k. split; [exact Hin | split; [exact Hf | exact Hx]]. }
  destruct (F (bv_unsigned x) ltac:(lia) Hk Ho) as [E _].
  rewrite wa_unsigned_idA in E. exact E.
Qed.
(** The remaining API statements at the instance (read side; gzsetparams and gzclose open). *)
Hypothesis GZSP : gzsetparams_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL
  IRealS.iblocks genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0 crKP.
Hypothesis GZCLOSE : gzclose_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Hypothesis GZREAD : gzread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZS : gzseek_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi.
Hypothesis GZGETS : gzgets_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZB : gzbuffer_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZERROR : gzerror_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA gclientA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZFREAD : gzfread_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA gclientA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZUNGETC : gzungetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZTELL : gztell_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZEOF : gzeof_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZOFFSET : gzoffset_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZREWIND : gzrewind_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks genvA
  gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZCLEARERR : gzclearerr_stmtA GOPS gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC : gzgetc_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZGETC_ : gzgetc__stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis GZDIRECT : gzdirect_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames rd_eof RTA gnstepA fk_pcr cr_pcr lv_pd.
Hypothesis CASE11 : CS 11.

(** The kit's premises, as GzHaltsWalkB.fuzz_walk_inst fills them. *)
Local Ltac kfill0 :=
  first [ exact STKB | exact STKV | exact HKEPTF
        | exact rta_art_facts | exact gA_nstep_obs | exact (fun _ _ _ _ => eq_refl) | exact (fun _ _ => eq_refl)
        | exact gA_env_laws | exact gA_client_laws | exact gA_cl_push_laws | exact gA_client_sub
        | exact (gA_law_A_keep RTA) | exact (gA_law_fdropA RTA)
        | exact (gA_zrd_keep gaddr dx ds dw dp dh db dinv) | exact gA_zri_keep | exact gA_rd_env | exact gA_wr_env
        | exact rta_asan_memset | exact rta_asan_memcpy | exact rta_alloca_poison | exact rta_allocas_unpoison
        | exact credit_budget_pcr | exact (gA_vla_open_z gnstepA obsF emit) | exact (gA_vla_open_na gnstepA obsF emit)
        | exact (gA_vla_close_a gnstepA obsF emit) | exact gA_cframe
        | exact lv24_inst | exact hpot0_inst | exact hpot_back_inst | exact hpot_keep_inst
        | eassumption | (intros; lia) | reflexivity ].

Local Ltac show_rest0 := try kfill0; match goal with |- ?g => fail 0 "UNFILLED:" g end.

(** The write side's API statements at the instance (GzBT/GzApiInstW). *)
Lemma gzputs_l : gzputs_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstW.gA_gzputs_inst; show_rest0. Qed.
Lemma gzfwrite_l : gzfwrite_stmtA GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstW.gA_gzfwrite_inst; show_rest0. Qed.
Lemma gzflush_l : gzflush_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstW.gA_gzflush_inst; show_rest0. Qed.
Lemma gzputc_l : gzputc_stmtAr GOPS gfuel gpcA STK gaddr ZRD zriA d_tin d_tout i_tin i_tout DBL IRealS.iblocks
  genvA gframeA clA_live clA_frames wr_ok RTA gnstepA fk_pcr cr_pcr lv_pd crC crK crphi crPHI0.
Proof. eapply GzApiInstW.gA_gzputc_inst; show_rest0. Qed.

Local Ltac kfill := first [ kfill0 | exact gzputs_l | exact gzfwrite_l | exact gzflush_l | exact gzputc_l ].
Local Ltac show_rest := try kfill; match goal with |- ?g => fail 0 "UNFILLED:" g end.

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
Lemma case16_inst : CS 16.
Proof. eapply HarnessCase16.case16A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case17_inst : CS 17.
Proof. eapply HarnessCase17.case17A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case19_inst : CS 19.
Proof. eapply HarnessCase19.case19A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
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

(** HarnessCaseP: the ten cases 0, 5, 6, 7, 12, 13, 14, 15, 18, 20 (A's lemmas). *)
Lemma case0_inst : CS 0.
Proof. eapply HarnessCaseP.case0A with (wr_ok := wr_ok) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case5_inst : CS 5.
Proof. eapply HarnessCaseP.case5A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case6_inst : CS 6.
Proof. eapply HarnessCaseP.case6A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case7_inst : CS 7.
Proof. eapply HarnessCaseP.case7A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case12_inst : CS 12.
Proof. eapply HarnessCaseP.case12A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case13_inst : CS 13.
Proof. eapply HarnessCaseP.case13A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case14_inst : CS 14.
Proof. eapply HarnessCaseP.case14A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case15_inst : CS 15.
Proof. eapply HarnessCaseP.case15A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case18_inst : CS 18.
Proof. eapply HarnessCaseP.case18A with (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.
Lemma case20_inst : CS 20.
Proof. eapply HarnessCaseP.case20A with (rd_eof := rd_eof) (pc_of := gpcA) (stack_of := STK) (fk_of := fk_pcr) (lv_of := lv_pd); show_rest. Qed.

(** HarnessWalkF's CASES at the instance. *)
Theorem gA_cases_inst : forall cs, 0 <= cs < 26 -> CS cs.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzCasesInstB ()) [] "#%W[p%1p'2g008OS10g01;AS11g004bS12g00EmS13f0O2g01;\S14f0g005>S15g005\S16g006fS17Q16Q17g006AS18O1O1S19O1S1:!s2%;O2O2S1<g01<8f1!s{&=US1=g00DHS1>Q10f1Q13O3Q1=Q!s6+5Q!sv$!s;46Q!t6'?!sC57!sC+@!s`8!sc,AO1S1B!sh8!sK,CO1S1D!sK5!uX$E!sc8!tP,FO1S1G!tU8!tK$HO1S1I!sk8!sF$JO1S1K!sf8!tf$LO1S1M!sf8!sF$NO1S1O!sf8!u6$PO1S1Q!sF5:O1S1R!s^8F!uP%S!tC8!sC&T!s`8H!sC%U!s`8!sC&V!s`8J!sC%W!s`8!sC&X!s`8L!sC%Y!s`8!sC&Z!s`8N!sC%[!s`8!sC&\!s`8P!sC%]O3!s]3!s@&^O3O2!s$S!t7,2!|722!t,$!|722Q!|&12Q!{u12Q!{`12Q!{K12Q!{C12Q!{-12Q!zv12Q!zf12Q!zV12Q!zF12Q!z612Q!z-12Q!yy12Q!yl12Q!y_12Q!yR12Q!yE12Q!y812Q!y'12Q!xv12Q!xi12Q!x\12Q!xO-2Q!xBWg01=oS1_g01?NS1`g01@bS1ap,2DSg01B5S1bQ1aO1g01CKS1cg01Dcp,2CE!sJ$Q!sE&p,8strerrorp,9vsnprintfp,7d_init2!sY$O1p,9d_deflate!sC$resetp,8d_paramsp,5d_end!sV+7i!sg3i_in!sg'i!sg'5i!s\-O>S1dg01F7S1ep,4emitO1p,5gfuelg01GKS1fg01H_!u<&aQ1fp,2dxp,2dsp,2dwp,2dpp,2dhp,2dbp,4dinvO:S1gg01J5S1h!t{$tinp,6d_tou!tV%!s7%i!s7$g01KK!t2'!t&<O7S1ig01LeS1j!w5'N:S1kg01OQS1lg01PjS1mg01RDS1ng01S^S1og01U:S1pg01VTS1qg01WcS1rg01Y<S1sg01Z!tI&!ws/3crC!s+$Kp,5crphiO6S1tf3OLf0!yh&3!~B$g01[iS1uQ10Q13!s+$<Q1_Q1`!s|3Q1cQ1dQ!w76Q1fQ1gQ!vNGQ1iQ!uy&Q1kQ1lQ1mQ1nQ1oQ1pQ1qQ1rQ1sQ1tf1OLi203HcspB1120i212cspB0121S1vQ11Q12!u%$3O2Q14!s1$;!{[&\G!sO$0f4f0f3O7i221H!s9$2f0O1!|r,3!#5/63!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/13!#5/-3!#5/W!ss,4!x074!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x024!x0/4!x0V!#3i~!#3iK5!#5d,5!y]/!#5d$!s6%Q!#3r/!sJ&!#3w$!sG'!#3|&^0!#3|%6f0f5O7!#3w65!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX25!zX/5!zXX!sq'6!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq26!wq/6!wqT!#3I~!#3IK7!#3I,7!yF&!#3D$?!#3?0?!#3:%?!#35+_Y!#35%8f0f7!#3587!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z227!z2/7!z2V!so'8!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_28!w_/8!w_R!~i~!~iM9!~i-9!y4&!~i%@!~i1@!~i&@!~i,aB!~i&:f0f9!~i99!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx29!yx/9!yxT!sm':!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM2:!wM/:!wMP!~E~!~EM;!~E-;!xz&!~E%B!~E1B!~E&B!~E,bk!~E&<f0f;!~E9;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf2;!yf/;!yfR!sk'<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;2<!w;/<!w;N!}y~!}yM=!}y-=!xh&!}y%D!}y1D!}y&D!}y,dT!}y&>f0f=!}y9=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT2=!yT/=!yTP!si'>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%2>!w%/>!w%L!}U~!}UM?!}U-?!xV&!}U%E!}U1E!}U&E!}U,f=!}U&@f0f?!}U9?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB2?!yB/?!yBN!sg'@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo2@!vo/@!voJ!}1~!}1MA!}1-A!xD&!}1%G!}11G!}1&G!}1,gf!}1&Bf0fA!}19A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y02A!y0/A!y0L!se'B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]2B!v]/B!v]H!|e~!|eMC!|e-C!x2&!|e%I!|e1I!|e&I!|e,iO!|e&Df0fC!|e9C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv2C!xv/C!xvJ!sc'D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK2D!vK/D!vKF!|A~!|AME!|A-E!wx&!|A%K!|A1K!|A&K!|A,k8!|A&Ff0fE!|A9E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd2E!xd/E!xdH!sa'F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v92F!v9/F!v9D!{u~!{uMG!{u-G!wf&!{u%M!{u1M!{u&M!{u,la!{u&Hf0fG!{u9G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR2G!xR/G!xRF!s_'H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#2H!v#/H!v#B!{Q~!{QMI!{Q-I!wT&!{Q%O!{Q1O!{Q&O!{Q&p,6CASE11!{U&Jf0fI!{U9I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD2I!xD/I!xDD!s]'J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um2J!um/J!um@!{1~!{1MK!{1-K!wB&!{1%Q!{11Q!{1&Q!#7\+nK!{,&Lf0fK!{,9K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-2K!x-/K!x-B!s['L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[2L!u[/L!u[>!za~!zaMM!za-M!w0&!za%R!za1R!za&R!za+205!za&Nf0fM!za9M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt2M!wt/M!wt@!sY'N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI2N!uI/N!uI<!z=~!z=MO!z=-O!vv&!z=%S!z=1S!z=&S!z=,1_!z=&Pf0fO!z=9O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb2O!wb/O!wb>!sW'P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u72P!u7/P!u7:!yq~!yqMQ!yq-Q!vd&!yq%T!yq1T!yq&T!yq,3I!yq&Rf0fQ!yq9Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP2Q!wP/Q!wP<!sU'R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}2R!t}/R!t}8!yM~!yMMS!yM-S!vR&!yM%U!yM1U!yM&U!yM,53!yM&Tf0fS!yM9S!w>2S!w>2S!w>2S!w>2S!w>2S!w>2S!w>2S!w>/S!w>:!sS'T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk2T!tk/T!tk6!y%~!y%MU!y%-U!v@&!y%%V!y%1V!y%&V!y%,6]!y%&Vf0fU!y%9U!w+2U!w+2U!w+2U!w+2U!w+2U!w+2U!w+/U!w+8!sQ'V!tY2V!tY2V!tY2V!tY2V!tY2V!tY2V!tY/V!tY4!x]~!x]MW!x]-W!v-&!x]%W!x]1W!x]&W!x],8!$s?&Xf0fW!x]9W!vr2W!vr2W!vr2W!vr2W!vr2W!vr/W!vr6!sO'X!tG2X!tG2X!tG2X!tG2X!tG2X!tG/X!tG2!x9~!x9MY!x9-Y!ut&!x9%X!x91X!x9&X!x9,:!#\6&Zf0fY!x99Y!v`2Y!v`2Y!v`2Y!v`2Y!v`/Y!v`4!sM'Z!t52Z!t52Z!t52Z!t52Z!t5/Z!t50!wm~!wmM[!wm-[!ub&!wm%Y!wm1Y!wm&Y!wm,;[!wm&\f0f[!wm9[!vN2[!vN2[!vN2[!vN/[!vN2!sK'\!s{2\!s{2\!s{2\!s{/\!s{-!wI~!wIM]!wI-]!uP&!wI%Z!wI1Z!wI&Z!wI,=E!wI&^f0f]!wI9]!v<2]!v<2]!v</]!v<0!sI'^!si2^!si2^!si/^!si+!v}~!v}M_!v}-_!u>&!v}%[!v}1[!v}&[!v},>o!v}&`f0f_!v}9_!v&2_!v&/_!v&-!sG'`!sW2`!sW/`!sW&!vY~!vYMa!vY-a!u+&!vY%\!vY1\!vY&\!vY,@!$p1&bf0fa!vY9a!up/a!up+!sE'b!sE/b!sE$!v5~!v5Mc!v5-c!tr&!v5%]!v51]!v5&]!v5,BC!v5&df0fc!v51!sw'^!sw,^!sw1^!sw&^!sw,Cm!sw;n2001000010211000!s'$!sFp1!sF~!sF~!sF~!sF~!sF~!sF~!sF~!sFXi231opB212!#V0%!s+$1o").
Qed.

End CasesInst.
