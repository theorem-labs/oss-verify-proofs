(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require HarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib GzOblW GzOblC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80 PMemmove BrVsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require PGzPrintf PGzVprintf PGzVacate.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblC11 () := KReplay.lz_vm "#$-mC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE04GzC39PGzPrintf;gzp!s/$_okI9!t=m6GzInst4GzSt3GSt00C!t+z4gptr!vHw!t3&9GzModelsL3GDS!t7~!t7/IS!wSv5GzEnv3gcl!wTq3GzD9DrvGzDefs5ggops!vF~!vF,;gm_strerror!|:|6GzVsOf6gvs_of!t5w1P8F_fpglue6FPP_gz!v\~!v\,:gm_d_init2!t>~!t>,<!t>$deflate!uX~!uX3reset!zN~!zN1d_param!{g~!{g-8!t?$end!vm~!vm1i!yG~!yG7i_in!yG~!yG6i!yG~!yG38!t>$end!#75qH<GzStackTable=!sk$stack!#4py!uO45gm_cs!t9~!t91xs!#?Dz5gadd!#?E~!#?E+6gm_zrd!t:~!t:3i!#4S~!#4S1tin!t<~!t<,9!t<%ou!}x~!}x4!uS~!uS4i!uS~!uS2:gm_dblocks!#6}~!#6}0!t>&!#F}z4genv!t+|6gframe!t-|7gclient!t/|:g_env_law!xa~t5GzObl<!#5G$_!vQ%!t<~!t<-i_!wg{!#8}$wr_okC;!uB|8!uB$C113C11<gm_gzv!#To$C47Corelib7Classes?Relation!s6&;reflexivityI!sT,Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!t6EBPreOrder_R!t?&e!sw<;le_preorderK!w[n2Gz;GzContracts5gz_fn0II!t1~!t1%0K!vx?1!w>,4Init5Logic3and00!sA82eq!s@49Datatypes4bool!wu>3lebK!scA1!sc<6leb_le!w\~!w\&1K!up;1!tK~!tK&2!t1~!t1&3!t1~!t1&4!t1~!t1&5!t1~!t1&6!t1~!t1&7!t1~!t1&8!t1~!t1&9!t1~!t1&:!t1~!t1&;!t1~!t1&<!t1~!t1&=!t1~!t1&>!t1~!t1&?!t1~!t1&@!t1~!t1&A!t1~!t1&B!t1~!t1&C!t1~!t1&D!t1~!t1&E!t1~!t1&F!t1~!t1&G!t1~!t1&H!t1~!t1&J!t1~!t1&K!t1~!t1&L!t1~!t1&M!t1~!t1&N!t1~!t1&O!t1~!t1&P!t1~!t1&Q!t1~!t1&R!t1~!t1&S!t1~!t1&T!t1~!t1&U!t1~!t1&V".
Open Scope Z_scope.

Section C11.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable gfuel : nat.

Local Notation vsn := (gvs_of F_fpglue.FPP_gz).
Local Notation gops := (ggops gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** The harness's five texts at [gvs_of FPP_gz]: each exists, and none is longer than 80 bytes. *)
Lemma gm_pf_some : HarnessCase11.pf_some gops.
Proof.
  unfold HarnessCase11.pf_some, SN_TEXT_MAX.
  split; [intros v _; destruct (GzPf80.gvs_d v) as (o & E & L); exists o; split; [exact E | lia]|].
  split; [intros b Hb; destruct (GzPf80.gvs_f b Hb) as (o & E & L); exists o; split; [exact E | lia]|].
  split; [intros c _; destruct (GzPf80.gvs_c c) as (o & E & L); exists o; split; [exact E | lia]|].
  split; [intros s Hs _; destruct (GzPf80.gvs_s s Hs) as (o & E & L); exists o; split; [exact E | lia]|].
  intros s Hs _; destruct (GzPf80.gvs_text s Hs) as (o & E & L); exists o; split; [exact E | lia].
Qed.

(** gzvprintf_ok's section hypotheses at the instance. *)
Local Ltac gm_vp :=
  first [ solve [eapply BrVsnprintf.br_vsn_call; [intros; reflexivity | intros; reflexivity | gm_num]]
        | gm_whyp
        | solve [eapply gm_gz_init; exact gm_snprintf3]
        | solve [eapply gm_gz_zero; exact gm_snprintf3]
        | solve [eapply gm_gz_comp2; exact gm_snprintf3]
        | solve [eapply PMemmove.mmv_call_ok; gm_whyp]
        | solve [gm_num] ].

Lemma gm_gz_vacate : PGzVacate.gz_vacate_stmt gops gfuel gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout
                       gm_dblocks gm_iblocks genv gframe wr_ok (sk_gz_vacate gm_cs gm_xs).
Proof.
  eapply PGzVacate.gz_vacate_ok with (client := gclient) (stack_of := stack_of).
  all: first [ gm_vp | solve [unfold sk_gz_vacate; apply fr_call; in_tac] ].
Qed.

Lemma gm_gzvprintf : gzvprintf_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  eapply PGzVprintf.gzvprintf_ok with (client := gclient) (vsn_stk := gm_xs XVsnprintf)
                                      (vac_stk := sk_gz_vacate gm_cs gm_xs).
  all: first [ gm_vp | exact gm_gz_vacate | solve [pose proof (lb_sk_gz_vacate gm_cs gm_xs); lia]
             (* zlib 1.4: gzvprintf takes gz_error's strong form (GzOblLib.gm_gz_error2) *)
             | solve [eapply gm_gz_error2; exact gm_snprintf3] ].
Qed.

Lemma gm_gzprintf : gzprintf_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                      gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_GzOblC11 ()) [] "##Jwp%1p'2g0000g001_g003=g004ZS10g006CS11g007lg009Kp,4CE__Q10Q!s=$:kg00<\g00>CO1g00?i!sI&!s4$AYg00CKg00E;g00Fl!sC/HZ!s4/JJ!s4/L<g00M!sU,O>p,5gfuelg00OZS12g00QES13g00S0S14O2g00T[g00V9g00Weg00YQg00[?g00\ng00^\g00`Kg00b;g00ck!t,&p,4RN__!sh$eIg00fig00hJ!sE6ing00k\g00mJg00nhg010]g011KS15g011iS16g012EQ15Q!s1$3:O3Q12Q13Q14g013_O3S17O4g015BS18Q18!sP%6eS19!sQ+f0O3O2f0!so$5g017Cg017^S1:g0188S1;g018XS1<f1f0O2g0195S1=O3Q16f2f1O2pB1000S1>Q16!sK%Q1:Q1;Q1<!sG%Q1=O3S1?!sO%Q1?Q16f3f2!sa'g019U!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1@!u,%Q1>pB1120!s+$1S1Af0Q!u[-g01:5O3S1Bg01;X!ti$=O2S1C!tw+!sU$B!ty&dO3i221HpB2122Q1@Q!sx6<2O3S1DQ!sk3D!sk,!sf@=UO3S1E!sf4E!sfJ?8O3S1F!sf4F!sfJ@[O3S1G!sf4G!sfJB>O3S1H!sf4H!sfJCaO3S1I!sf4I!sfJEDO3S1J!sf4J!sfJFgO3S1K!sf4K!sfJHJO3S1L!sf4L!sfJImO3S1M!sf4M!sfJKPO3S1N!sf4N!sfJM3O3S1O!sf4O!sfJNVO3S1P!sf4P!sfJP9O3S1Q!sf4Q!sfJQ\O3S1R!sf4R!sfJS?O3S1S!sf4S!sfJTbO3S1T!sf4T!sfJVEO3S1U!sf4U!sfJWhO3S1V!sf4V!sfJYKO3S1W!sf4W!sfJZnO3S1X!sf4X!sfJ\QO3S1Y!sf4Y!sfJ^4O3S1Z!sf4Z!sf@7!sV47!t>J_WO3S1[!sf4[!sfJa:O3S1\!sf4\!sfJb]O3S1]!sf4]!sfJd@O3S1^!sf4^!sfJecO3S1_!sf4_!sfJgFO3S1`!sf4`!sfJhiO3S1a!sf4a!sfJjLO3S1b!sf4b!sfJkoO3S1c!sf4c!sfJmRO3S1d!sf4d!sfJo5O3S1e!sf4e!sfI20XO3S1f!sf4f!sfJ2;O3S1g!sf4g!sf3i231gn01123000V01!s$mi242cfpB0124OKo").
Qed.

(** Harness case 11 at the instance (GzTop's [ob_case11]). *)
Lemma gm_case11 : case_stmt gops ghops gfuel gaddr (gzio_gz_stack gm_cs gm_xs) gm_zrd gm_zri gm_d_tin gm_d_tout
                    gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe gclient 11.
Proof.
  pose proof (gzio_STK gm_cs gm_xs) as STK. pose proof g_env_laws as LAWS.
  pose proof g_fclient as L_fclient. pose proof g_csub as L_csub.
  pose proof (gzops_bind gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end) as GBIND.
  pose proof (gzops_ret gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end) as GRET.
  pose proof (g_vla_open_spec gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end emit_out) as VLA_OPEN.
  pose proof (g_vla_close_spec gm_strerror vsn gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                gm_i_inflate gm_i_reset gm_i_end emit_out) as VLA_CLOSE.
  pose proof g_wr_env as L_wr_env.
  pose proof gm_gzprintf as GZPRINTF. pose proof gm_pf_some as PFS.
  eapply HarnessCase11.case11 with (wr_ok := wr_ok) (stack_of := stack_of); try eassumption.
  - exact gm_ob_zrd_keep.
  - exact gm_ob_zri_keep.
Qed.

(** GzOblC's open list, closed at [gvs_of FPP_gz]. *)
Theorem gm_open_c_inst : gm_open_c vsn gfuel.
Proof. constructor. exact gm_case11. Qed.

End C11.
