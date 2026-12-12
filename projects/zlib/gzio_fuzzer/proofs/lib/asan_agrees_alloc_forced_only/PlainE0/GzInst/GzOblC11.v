(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require HarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib GzOblW GzOblC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80 PMemmove BrVsnprintf.
(* E0's editions of the 1.4 printf walks, over E0's GzC3/GzPrintf (as BrVsnprintf) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require PGzPrintf PGzVprintf PGzVacate.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblC11 () := KReplay.lz_vm "#$%QC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only7PlainE04GzC39PGzPrintf;gzp!s/$_okI9!t7g6GzInst4GzSt3GSt00C!s~t4gptr!v6q!t,&9GzModelsL3GDS!t1~!t1%IS!w;p5GzEnv3gcl!w<k3GzD9DrvGzDefs5ggops!v4~elsL;gm_strerror!{bv6GzVsOf6gvs_of!t/q1P8F_fpglue6FPP_gz!vJ~elsL:gm_d_init2!t8~elsL<!t8$deflate!uL~!uL,reset!z&~!z&'d_param!{=~!{=$8!t9$end!v[~!v['i!y%~!y%1i_in!y%~!y%0i!y%~!y%,8!t8$end!#6?kH<GzStackTable=!se$stack!#4-s!uC45gm_cs!t3~!t3'xs!#=|t5gadd!#=}~elsL6gm_zrd!t4~!t4,i!#3i~!#3i'tin!t6~elsL9!t6%ou!}B~!}B-!uG~!uG-i!uG~!uG+:gm_dblocks!#6/~!#6/&!t8&!#E9t4genv!s~v6gframe!t$v7gclient!t%v:g_env_law!xCy5GzObl<!#4W$_!v?%!t6~!t6$i_!wOu!#7{$wr_okC;!u6v8!u6$C113C11<gm_gzv!#R;$C47Corelib7Classes?Relation!s6&;reflexivityI!sT,Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!t6EBPreOrder_R!t?&e!sw<;le_preorderK!wOh2Gz;GzContracts5gz_fn0II!t'~0K!vl?1!w2,4Init5Logic3and00!sA82eq!s@49Datatypes4bool!wi>3lebK!scA1!sc<6leb_le!wP~01K!uj;1!tE~02!t'~03!t'~04!t'~05!t'~06!t'~07!t'~08!t'~09!t'~0:!t'~0;!t'~0<!t'~0=!t'~0>!t'~0?!t'~0@!t'~0A!t'~0B!t'~0C!t'~0D!t'~0E!t'~0F!t'~0G!t'~0H!t'~0J!t'~0K!t'~0L!t'~0M!t'~0N!t'~0O!t'~0P!t'~0Q!t'~0R!t'~0S!t'~0T!t'~0U!t'~0V".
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
  ltac2:(KReplay.run1z_chk (kr_t_GzOblC11 ()) [] "##Jwp%1p'2g0000g001Yg0031g004HS10g005kS11g007Ng008gp,4CE__Q10Q!s=$:Ag00;lg00=MO1g00>m!sI&!s4$@Wg00BCg00Cmg00EX!sC/G@!s4/Hj!s4/JVg00L!sG,O>p,5gfuelg00MhS12g00OMS13g00Q2S14O2g00RWg00Sog00UUg00W;g00Xcg00ZLg00\4g00]]g00_Gg00a1!t,&p,4RN__!sh$bIg00ccg00e>!sE6f\g00hDg00ilg00kDg00m3g00maS15g00n?S16g00n[Q15Q!s1$oPO3Q12Q13Q14g0105O3S17O4g011RS18Q18!sP$12oS19!sQ+f0O3O2f0!so$5g013Mg013hS1:g014BS1;g014bS1<f1f0O2g015?S1=O3Q16f2f1O2pB1000S1>Q16!sK%Q1:Q1;Q1<!sG%Q1=O3S1?!sO%Q1?Q16f3f2!sa'g015_!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1@!u,%Q1>pB1120!s+$1S1Af0Q!u[-g016?O3S1Bg017\!ti$=O2S1C!tw+!sU$B!ty&dO3i221HpB2122Q1@Q!sx686O3S1DQ!sk3D!sk,!sf@9SO3S1E!sf4E!sfJ;0O3S1F!sf4F!sfJ<MO3S1G!sf4G!sfJ=jO3S1H!sf4H!sfJ?GO3S1I!sf4I!sfJ@dO3S1J!sf4J!sfJBAO3S1K!sf4K!sfJC^O3S1L!sf4L!sfJE;O3S1M!sf4M!sfJFXO3S1N!sf4N!sfJH5O3S1O!sf4O!sfJIRO3S1P!sf4P!sfJJoO3S1Q!sf4Q!sfJLLO3S1R!sf4R!sfJMiO3S1S!sf4S!sfJOFO3S1T!sf4T!sfJPcO3S1U!sf4U!sfJR@O3S1V!sf4V!sfJS]O3S1W!sf4W!sfJU:O3S1X!sf4X!sfJVWO3S1Y!sf4Y!sfJX4O3S1Z!sf4Z!sf@7!sV47!t>JYQO3S1[!sf4[!sfJZnO3S1\!sf4\!sfJ\KO3S1]!sf4]!sfJ]hO3S1^!sf4^!sfJ_EO3S1_!sf4_!sfJ`bO3S1`!sf4`!sfJb?O3S1a!sf4a!sfJc\O3S1b!sf4b!sfJe9O3S1c!sf4c!sfJfVO3S1d!sf4d!sfJh3O3S1e!sf4e!sfJiPO3S1f!sf4f!sfJjmO3S1g!sf4g!sf3i231gn01123000V01!s$mi242cfpB0124OKo").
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
