(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require HarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib GzOblW GzOblC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80 PMemmove BrVsnprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require PGzPrintf PGzVprintf PGzVacate.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblC11 () := KReplay.lz_vm "#$&7C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzC39PGzPrintf;gzp!s/$_okI!t0i6GzInst4GzSt3GSt00C!t#u4gptrC:!s~h7PlainE0!t-&9GzModelsL3GDS!t2~!t2&IS!w?q5GzEnv3gcl!w@l3GzD9DrvGzDefs5ggops!v7~!v7$;gm_strerror!{bo6GzVsOf6gvs_of!u<r1P8F_fpglue6FPP_gz!vE~!vE$:gm_d_init2!t9~!t9$<!t9$deflate!uN~!uN-reset!z$~!z$+d_param!{<~!{<%8!t:$end!v^~!v^+i!y-~!y-2i_in!y-~!y-1i!y-~!y--8!t9$end!#6DlH<GzStackTable=!sf$stack!#49t!uE45gm_cs!t4~!t4+xs!#>0u5gadd!#>1~!u5$6gm_zrd!t5~!t5-i!#3t~!#3t+tin!t7~!t7$9!t7%ou!}K~!}K/!uI~!uI/i!uI~!uI,:gm_dblocks!#6<~!#6<'!t9&!#EKu4genv!t#w6gframe!t%w7gclient!t&w:g_env_law!xHz5GzObl<!#4c$_!vB%!t7~!t7%i_!wSv!#82$wr_okC;!u8w8!u8$C113C11<gm_gzv!#RY$C47Corelib7Classes?Relation!s6&;reflexivityI!sT,Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!t6EBPreOrder_R!t?&e!sw<;le_preorderK!wQi2Gz;GzContracts5gz_fn0II!t+~00K!vn?1!w4,4Init5Logic3and00!sA82eq!s@49Datatypes4bool!wk>3lebK!scA1!sc<6leb_le!wR~n01K!uk;1!tF~n02!t+~n03!t+~n04!t+~n05!t+~n06!t+~n07!t+~n08!t+~n09!t+~n0:!t+~n0;!t+~n0<!t+~n0=!t+~n0>!t+~n0?!t+~n0@!t+~n0A!t+~n0B!t+~n0C!t+~n0D!t+~n0E!t+~n0F!t+~n0G!t+~n0H!t+~n0J!t+~n0K!t+~n0L!t+~n0M!t+~n0N!t+~n0O!t+~n0P!t+~n0Q!t+~n0R!t+~n0S!t+~n0T!t+~n0U!t+~n0V".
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

(** gzvprintf's second vacate is a call to gz_vacate (GzC3/PGzVacate), whose stack
    budget is the table's [sk_gz_vacate]; gz_vacate calls gz_comp. *)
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
  ltac2:(KReplay.run1z_chk (kr_t_GzOblC11 ()) [] "##Jwp%1p'2g0000g001Rg002kg004CS10g005gS11g007Kg008ep,4CE__Q10Q!s=$:@g00;lg00=FO1g00>g!sI&!s4$@Rg00B?g00Cjg00EV!sC/G?!s4/Hj!s4/JWg00LB!s9+O>p,5gfuelg00MkS12g00OQS13g00Q7S14O2g00R]g00T6g00U]g00WDg00Xmg00ZWg00\@g00]jg00_Ug00a@!t,&p,4RN__!sh$bYg00d4g00eP!sE6fog00hXg00jAg00kZg00mJg00n8S15g00nVS16g00o2Q15Q!s1%gO3Q12Q13Q14g010LO3S17O4g011jS18Q18!sP$13HS19!sQ+f0O3O2f0!so$5g013fg014AS1:g014[S1;g015;S1<f1f0O2g015XS1=O3Q16f2f1O2pB1000S1>Q16!sK%Q1:Q1;Q1<!sG%Q1=O3S1?!sO%Q1?Q16f3f2!sa'g0168!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1@!u,%Q1>pB1120!s+$1S1Af0Q!u[-g016XO3S1Bg0186!ti$=O2S1C!tw+!sU$B!ty&dO3i221HpB2122Q1@Q!sx68PO3S1DQ!sk3D!sk,!sf@9nO3S1E!sf4E!sfJ;!xP$F!sf4F!sfJ<jO3S1G!sf4G!sfJ>HO3S1H!sf4H!sfJ?fO3S1I!sf4I!sfJADO3S1J!sf4J!sfJBbO3S1K!sf4K!sfJD@O3S1L!sf4L!sfJE^O3S1M!sf4M!sfJG<O3S1N!sf4N!sfJHZO3S1O!sf4O!sfJJ8O3S1P!sf4P!sfJKVO3S1Q!sf4Q!sfJM4O3S1R!sf4R!sfJNRO3S1S!sf4S!sfJP0O3S1T!sf4T!sfJQNO3S1U!sf4U!sfJRlO3S1V!sf4V!sfJTJO3S1W!sf4W!sfJUhO3S1X!sf4X!sfJWFO3S1Y!sf4Y!sfJXdO3S1Z!sf4Z!sf@7!sV47!t>JZBO3S1[!sf4[!sfJ[`O3S1\!sf4\!sfJ]>O3S1]!sf4]!sfJ^\O3S1^!sf4^!sfJ`:O3S1_!sf4_!sfJaXO3S1`!sf4`!sfJc6O3S1a!sf4a!sfJdTO3S1b!sf4b!sfJf2O3S1c!sf4c!sfJgPO3S1d!sf4d!sfJhnO3S1e!sf4e!sfJjLO3S1f!sf4f!sfJkjO3S1g!sf4g!sf3i231gn01123000V01!s$mi242cfpB0124OKo").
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
