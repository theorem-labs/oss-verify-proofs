(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzioHarness GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require HarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzEnv GzMem GzModels GzObl GzOblRead GzOblLib GzOblW
  GzOblC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzC3 Require GzPf80 PGzPrintf PGzVprintf PGzVacate PMemmove BrVsnprintf.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_GzOblC11 () := KReplay.lz_vm "##veC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit4GzC39PGzPrintf;gzp!s/$_okI!s~_6GzInst4GzSt3GSt00C!suk4gptr!stg8GzModels3GDS!swrIS!v]g5GzEnv3gcl!v^b3GzD9DrvGzDefs5ggops!uhp;gm_strerror!zOe6GzVsOf6gvs_of!sv`1P8F_fpglue6FPP_gz!unp:gm_d_init2!s~p<!s~$deflate!u$vreset!xptd_param!yqq8!t#$end!u}ti!x#zi_in!x#yi!x#v8!s~$!v~c3GzH<GzStackTable=!s\$stack!}zc!u$35gm_cs!sytx!syh4GzSt5gadd!#:Cp6gm_zrd!szvi!}evtin!s|p9!s|%ou!{bw!t{wi!t{u:gm_dblocks!#3_t!s~m!#@C$4genv!sum6gframe!swm7gclient!sxm:g_env_law!vekObl<!~T%_!uto!s}+i!s}m!#5L$wr_okC:!zZhOblC113C11<gm_gzv!#K_$C47Corelib7Classes?Relation!s6&;reflexivityI!sT,Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!t6EBPreOrder_R!t?&e!sw<;le_preorderK!w5_2Gz;GzContracts5gz_fn0II!szu0K!vZ?1!vx,4Init5Logic3and00!sA82eq!s@49Datatypes4bool!wW>3lebK!scA1!sc<6leb_le!w>v1K!ua;1!t<v2!szv3!szv4!szv5!szv6!szv7!szv8!szv9!szv:!szv;!szv<!szv=!szv>!szv?!szv@!szvA!szvB!szvC!szvD!szvE!szvF!szvG!szvH!szvJ!szvK!szvL!szvM!szvN!szvO!szvP!szvQ!szvR!szvS!szvT!szvU!szvV".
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
  ltac2:(KReplay.run1z_chk (kr_t_GzOblC11 ()) [] "##Jwp%1p'2g0000g001Hg002Wg003eS10g0056S11g006Gg007Wp,4CE__Q10Q!s=$8hg00:Ag00;QO1g00<`!sI&!s4$>8g00?Rg00@jg00BC!sC/CY!s4/E1!s4/FKg00Gc!s9+O>p,5gfuelg00I9S12g00JUS13g00KhS14O2g00M;g00NJg00O^g00Q2g00RHg00S_g00U5g00VLg00Wdg00Y<!t,&p,4RN__!sh$ZKg00[\g00\n!sE6^Cg00_Zg00a1g00b@g00c^g00dLS15g00djS16g00eFQ15Q!s1$f;O3Q12Q13Q14g00f`O3S17O4g00h4S18Q18!sP%iHS19!sQ+f0O3O2f0!so$5g00ifg00jAS1:g00j[S1;g00k;S1<f1f0!tn$kXS1=O3Q16f2f1O2pB1000S1>Q16!sK%Q1:Q1;Q1<!sG%Q1=O3S1?!sO%Q1?Q16f3f2!sa'g00l8!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1@!u,%Q1>pB1120!s+$1S1Af0Q!u[-g00lXO3S1Bg00ml!ti$=O2S1C!tw+!sU$B!ty&dO3i221HpB2122Q1@Q!sx6nFO3S1DQ!sk3D!sk,!sf@oZO3S1E!sf4E!sfI10nO3S1F!sf4F!sfJ2BO3S1G!sf4G!sfJ3VO3S1H!sf4H!sfJ4jO3S1I!sf4I!sfJ6>O3S1J!sf4J!sfJ7RO3S1K!sf4K!sfJ8fO3S1L!sf4L!sfJ::O3S1M!sf4M!sfJ;NO3S1N!sf4N!sfJ<bO3S1O!sf4O!sfJ>6O3S1P!sf4P!sfJ?JO3S1Q!sf4Q!sfJ@^O3S1R!sf4R!sfJB2O3S1S!sf4S!sfJC!~^$T!sf4T!sfJD!~^$U!sf4U!sfJE!~^$V!sf4V!sfJG!~^$W!sf4W!sfJH!~^$X!sf4X!sfJI!~^$Y!sf4Y!sfJK!~^$Z!sf4Z!sf@7!sV47!t>JLRO3S1[!sf4[!sfJMfO3S1\!sf4\!sfJO:O3S1]!sf4]!sfJPNO3S1^!sf4^!sfJQbO3S1_!sf4_!sfJS6O3S1`!sf4`!sfJTJO3S1a!sf4a!sfJU^O3S1b!sf4b!sfJW2O3S1c!sf4c!sfJXFO3S1d!sf4d!sfJYZO3S1e!sf4e!sfJZnO3S1f!sf4f!sfJ\BO3S1g!sf4g!sf3i231gn01123000V01!s$mi242cfpB0124OKo").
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
