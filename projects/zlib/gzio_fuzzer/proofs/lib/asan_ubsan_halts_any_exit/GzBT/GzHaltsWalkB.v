(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts RT_iclifts RT_stackmalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface D_libiface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB GzZrdB GzZriB GzFkA GzStackB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessWalkF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzHaltsWalkB () := KReplay.lz_vm "##8TC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rts!swg6RT_rep3RTAI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!vkqART!swp;af_acc_li!wli;RT_artfacts=rta_art_!s4$!vH,5Lists7ListDef6Forall00!vi<4prod!sF/!xA4Z!w,hA6Shadow3acc!sue3Lib6ImageA5bsegsC!uV;3fst!sC=snd!x`p8ACC_LITS!tA25Logic3iffC46Std!wo+4List2In!sV,7Classes9MorphismsDiff_impl_subrelation!sn7=!x\%_f!s,$K!xaA1!uoe4GzBH;HarnessProP6HW_TPL!~~>Z!~YI1K!v^72or02I!s@8eq!{J4!sZ,!s@95False!#4|-!s]2!tS:eq!s@4!vz-list!uZ/!sF81".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** L_ssp: the stack guard's 8 bytes are a client static: one of B/RT_iface's CLIENT_STATIC ranges holds them, clear
    of RT_STATIC and of the lib's cells (B/D_libiface.LIB_FP).  The range is picked out of the list by the proof (A's
    form: no address literal here). *)
Local Ltac ssp_range pick :=
  eexists _, _; split; [unfold CLIENT_STATIC; cbn [In]; pick|];
  unfold B.D_iface.SSP_GUARD; split; [lia|]; split; [lia|];
  let x := fresh "x" in let Hx := fresh "Hx" in let Hin := fresh "Hin" in
  split;
  intros x Hx (? & ? & Hin & ?); cbv [RT_STATIC B.D_libiface.LIB_FP] in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin.

Lemma gA_l_ssp : forall c s sp, gclientA c s sp B.D_iface.SSP_GUARD 8.
Proof.
  intros c s sp. right; left.
  first [ ssp_range ltac:(left; reflexivity) | ssp_range ltac:(right; left; reflexivity)
        | ssp_range ltac:(do 2 right; left; reflexivity) | ssp_range ltac:(do 3 right; left; reflexivity)
        | ssp_range ltac:(do 4 right; left; reflexivity) | ssp_range ltac:(do 5 right; left; reflexivity) ].
Qed.

(** ACCT: the harness's template literal (HW_TPL, 12 bytes) is accessible, an [af_acc_lits] row. *)
Lemma gA_acct : forall (Σ : rts RTA) m, ART RTA Σ m -> acc bsegs m HW_TPL 12.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzHaltsWalkB ()) [] "#$3&p%1p%2p%3p%4p%5p'2g0000g001AS10O1g002PS11g0033S12g003QS13Q!s%1g0046S14O1O1S15O1S16O1S17!s7%8O1!sq$4[Q11Q12Q16O1O1O1pB1!t=%5=Q10f1f0O3g006NQ10g007gf2!s;$5g009ES19g009fg00:FS1:Q1:O2S1;Q1;g00:dS1<g00<3S1=f2g00=FQ!sK$f0O3S1>g00=c!s8/?O4i201rpB0120g00>@S1@!tP$?VQ19Q!t%$Q1<Q1=f3Q1>Q1?O4!sT%S1AQ1@O3!tJ%?oS1BQ1;f0!s;$S1C!s_,5!s_1f!um+i211xpB1121S1DO2g00@F!tE34!sd1!tB'Q!t0/6!t0;!t'%f0O3i225lemma!sI$2g00A7!sg$!u<%f0O2Q1Df0g00AYS1E!vE%g00B9g00CSS1F!xX+D1S1GQ!x['HO1S1IO1S1JO4S1Kg00DVS1Lg00E0S1M!t4$!sv&Q!sl'!s%-G!s%$!s//!sA/!ya$NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1T!ya%!s$/S1U!t9'!s|+!t}&VO1S1W!s2%XO4S1Y!tl@!s%8GQ17O1S1ZO1S1[O1S1\!tF']O1S1^!t\1Q!v8%_!yo$EJS1`Q!v5E!u1+!uU8a!sY$!uO%!uH$b!s>%cO4S1dQ1_O3S1eQ!t8HG!s+-!s/%!w#$fO1S1g!t?'h!tP3i!sq$!wV$jO4S1k!tC&l!tC7i!t}'G!~X$S1mO1S1nO1O4S1o!s`&p!t}L!yI/!w@$S1qO1S1rO!vG4s!vG-GQ!zk%tO1S1u!sH$4S1v!tM&wQ!w^K!v&2!sL$!zf$xO4S1y!sv&zQ!xVN!s22nO1S1{O1S1|O1S1}O1S1~!uG$20!tK67O1S21O4S22!tK%23!vjK!sv8WO1S24O4S25!sv&6!uCL!u:%~O1S2!te$8!t-64!w@$29!t'&:!t{L!ss3!ts%;!sn&<!w8N!tk%=!tk6tO1S2>O4S2?!s~&@!tnL=!tn8A!sn&B!vcO!vf%}O!xc$C!s~1!tx&3Q!~U&2DO4S2E!t5&F!u}OCO1S2G!u,3!uu$H!sv&I!uuL!sn31cO4S2J!sn&K!sn7s!sq48O1S2LO1S2MO1S2NO1S2O!yG%P!sp&Q!#30Q!s%+[!to1!ty/!se'2OO1S2R!s=$4S2S!tA&T!tAO!s/%g!t7;2N!t&%U!t&&V!uEXf!t,7!t/&M!t/%W!t/&X!t/L!s/5PO1S2Y!t:9!vV/13Q1RO1S2Z!sB&4S2[!tN&\!#5aN!#>K,!tF%S2]!tIE!v5+!#=}$2^O1S2_O1S2`!sU%S2aO4S2b!ta&c!x>T!tTD!sO$!tG%dO1S2e!tG'fO4S2g!tG&h!~cR!t\2!z\$i!s~%jO1S2kO1S2l!tg6!uf%m!tE&n!xqOGQ!sx8!ua0!}N$oO1S2p!sE$4S2q!t:&r!z,T2kO!uH$s!tB7!t4%tO4S2u!t0&v!x+N!s{6!wX%w!ss&x!wXUGQ2j!s|3!t&'!w=$!#>C%2z!t&W!z4,mO1S2{O!v:$|O1S2}O1S2~!tE61xO4S30!tE%31!#3XP!sx9FQ!xI$4S3!#?<%33!}~O!vE%}O1S34!t,91GQ!#HX%35O4S36!t5&7!vSOGQ34O1S38!t0;t!s5$4S3!#?U%3:!u<N!s}62DO4S3!#?Z%3<!~,[{O1S3=O1S3>O1S3?O1S3@!u:;IO!vD$AO4S3B!tH&C!u=O@!u=:D!ss&E!w9R!t}$F!s{5tO4S3G!s{&H!tpO!ss51FQ2e!x%%I!sx&J!w4RGQ!v|%KO1S3L!t05jO4S3M!t'&N!|CN!ss6!wd%O!ss&P!#6nP!tp%Q!tp5FQ1u!uz%R!t$&S!tuO!sx82i!sx%T!sx&U!~5R!u$%!zz$VO1S3W!t33!#8z'2dO!zw$XO4S3Y!t=&Z!z&RWO1S3!#C@3Q1!s{$\!s{&]!z&O!ss5!tp%^!ss&_!y}U!v#$`O1S3a!tx:!#?`%3c!txO!ss6FQ2!t6$dO4S3e!s{&f!vrR!sh$!#Ew3!#I#$3h!s{&i!txO!ss5!#7{$j!ss&k!tpQ!s%&|O1S3lO1S3m!t-3!v&&R!{2%n!t5&o!t5T!#F/'!t&5L!t&%p!t&&q!y,R3Q!u1%rO1S3!#@i7!tS%2_O1S3tO!|9$uO4S3!#W:%3w!~JO!t05!ss%x!ss&y!~EOGQ3!#YD3!u&&8O1S3zO4S3{!t$&|!#5CN3Q!x:8!sx%}!sx&~!uoN!s2&SO1S40!t$7dO4S41!t$%42!#7?P40O1S43!s{4!~2$44!s{&5!t}N!ss63!ss$!#A5%4!#A5-_!s:&8!t/L!#bZ22DO4S4!#A2$!vsO!#L\3Q21O4S4:!spN!vf+qO1O1S4;!sx21FQ2^!|r$4<!toP!sp71!#Oc'4=O4S4>!twQ3Q!#au4Q!sp%?!sp<!#h4$ZO1S4@O4S4A!sP<a!uc${!uc%B!sM<!#dW&2o!tP$4S4C!x$Q!s5-2|O1S4DO1S4EO1S4!#B@73tO1S4GO4S4H!y:S!sx6!u}%I!y:TGQ4E!ss3O1Q!tg%J!x8T!y;%!uq$K!s}635O4S4L!ttW!su7!~j%!#Du$g00EdO2!s$;S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2Q1LQ1eQ56!s/$lQ55!s/$pQ54!s/$wQ53!s/$zQ5!sS$23Q51!s/$6Q50!s/$:Q4~!s/$<Q4}!s/$@Q4|!s/$BQ4{!s/$FQ4z!s/$IQ4y!s/$KQ4x!s/$QQ4w!s/$TQ4v!s/$VQ4u!s/$XQ4t!s/$\Q4s!s/$cQ4r!s/$hQ4q!s/$nQ4p!s/$rQ4o!s/$vQ4n!s/$xQ4m!s/$zQ4lQ1LQ31Q4k!s/$3Q4j!s/$7Q4i!s/$:Q4h!s/$<Q4g!s/$CQ4f!s/$EQ4e!s/$HQ4d!s/$JQ4c!s/$NQ4b!s/$PQ4a!s/$SQ4`!s/$UQ4_!s/$ZQ4^!s/$]Q4]!s/$_Q4\!s/$cQ4[!s/$fQ4Z!s/$iQ4Y!s/$kQ4X!s/$oQ4W!s/$qQ4V!s/$wQ4U!s/$yQ4T!s/$|Q4S!s/$~Q4RQ1LQ42Q4Q!s/$5Q4P!s/$7Q4Og00FAQ48Q4Ng00F[!#;2$O2O3!s$~!s$8Q1B!tK%g00G5S5!#{[$YQ!s/&d!s/'k!s/'o!s/'v!s/'y!s/&22!s/'5!s/'9!s/';!s/'?!s/'A!s/'E!s/'H!s/'J!s/'P!s/'S!s/'U!s/'W!s/'[!s/'b!s/'g!s/'m!s/'q!s/'u!s/'w!s/'!u3'30!s/'!u<'36!s/'!u<'3!u<'3B!s/'D!s/'G!s/'I!s/'M!s/'O!s/'R!s/'T!s/'!w-'3\!s/'^!s/'!uE'3e!s/'h!s/'j!s/'n!s/'p!s/'!w['3x!s/'{!s/'}!s/&41!s/'4!s/'!u`'1_!s8'!ui'4:!s/'<!s/'>!s/'!x9'4!x9'4!v5'4C!s/'!xB'4!v5'4!xK'4L!s/'Mg00GUQ1;O1!znE!s$~!s$4e!|''KQ1@O3eO2i231FpB2123!s+%i241HpB0124i251m!s1$5i262Σ!s2$6o").
Qed.

Section WalkInst.
Context {DS : Type}.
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
(** The deflate state's projections and invariant (as A). *)
Variable dx : DS -> deflate_state.
Variables (ds dw dp dh db : DS -> gptr).
Variable dinv : deflate_state -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : (IRealS.istate gptr) -> Z).
(** GzStackB's leaf budgets: the callees' and the interceptors'. *)
Variable cstack_of : gz_callee -> Z.
Variable xs : gz_xcA -> Z.
(** gzclose's credit constants (S2's refund form). *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).

Definition fuzz_walk_inst (CE : Ceiling) :=
  fun Hpush LFD MK_STK MKSTK MKSTEMP CLOSE CASES GZCLOSE CR_CLOSE_A REMOVE TAIL STKB GO_STEPF =>
  @fuzz_gzF_proof GSt gptr DS (IRealS.istate gptr) gclA
    (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE) (i_init2 CE) i_inflate
       i_reset (i_end CE))
    (hzops emit) gfuel gpcA (gstkA cstack_of xs) gaddr (zrdA gaddr dx ds dw dp dh db dinv) zriA d_tin d_tout i_tin
    i_tout (dblocksA ds dw dp dh db) IRealS.iblocks genvA gframeA gclientA clA_live clA_frames cl_pushA RTA
    rta_art_facts gnstepA gA_nstep_obs fk_pcr cr_pcr lv_pd (@cr_potw gptr DS (IRealS.istate gptr) crC crK crphi) eq_refl
    (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) gA_env_laws
    gA_client_laws Hpush (gA_law_A_keep RTA) gA_client_sp gA_client_sub
    LFD (gA_law_A_client RTA) gA_l_ssp gA_law_A_cl
    (gA_zrd_keep gaddr dx ds dw dp dh db dinv) gA_zri_keep wr_ok rd_eof gA_rd_env gA_wr_env rta_stack_malloc_2
    rta_asan_memcpy rta_asan_memset rta_alloca_poison
    (fun Σ m f k H Hin => af_frames_wr RTA rta_art_facts Σ m f k H Hin) gA_acct MK_STK
    MKSTK MKSTEMP CLOSE
    (fun _ => eq_refl) CASES crC crK crphi crPHI0 GZCLOSE eq_refl CR_CLOSE_A REMOVE TAIL
    credit_budget_pcr STKB ltac:(cbn [lv_pd]; lia)
    (fun f => HarnessDefsP.owned_len (dblocksA ds dw dp dh db) IRealS.iblocks 21 f
                ltac:(intros d; cbn [dblocksA length]; lia) ltac:(intros i; unfold IRealS.iblocks; destruct (IRealS.ii_w i); cbn [length]; lia))
    GO_STEPF.

End WalkInst.
