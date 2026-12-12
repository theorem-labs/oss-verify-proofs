(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzEnv GzModels GzModelsGm GzTop GzObl GzOblRead GzOblLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_GzOblAll () := KReplay.lz_vm "##k}I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit6GzInst8GzOblAll4Open7gm_open00C9!t&e:GzModelsGm>gm_obligations!t+`3GzP7GzOpenP?snprintf1_cspecI!u,f4GzSt3GSt!u|i!su$4gptr!tkg5GzEnv3gcl!tli8!wj'5gm_cs!ugl5gaddrC!uhl4genv!sum6gframe!zFd6GzLib!zE,3!zE%!s~`2Gz;GzContracts>gzclose_w_stmt!u%aLib5Image5psegs!yXp3GDS!swrIS!whcD9DrvGzDefs5ggop!uiq;gm_strerror!t#p:gm_d_init2!s~p<!s~$deflate!u$vreset!w%td_param!x&q8!t#$end!u}ti!x#zi_in!x#yi!x#v8!s~$!v~c!#5c17!sZ$pc!~ucH<GzStackTable=!s\$stack_of!u|p5gm_x!zwq6gm_zrd!szvi!|ovtin!s|p9!s|%ou!zlw!t{wi!t{u:gm_dblocks!~iu!s~m!#D7$wr_ok!~bo<gzflush!#AEd!t#2;gzputc!s~t@gzset!#:a$!u'z!s~u=gzfwrite!#ELeGzH;HarnessDefs9cas!s}i!#Cd/h!#Cdb!#8f9gz!#8i$!{yg!#KD$7gclientK47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3K!uUiTopFgz_machine!#UK-01!#4[iOblLib<gm_ob_gzopen!t$p=!t$'close!xejObl!#XS$_zrd_keep!t#vi!t#r!w&+tell!s}m;!s}'e!#BLh!u|0gzoff!#FKi!t#%@!x~,earerr!u&vrewi!#KQh!t#2buffer!y%vseek!s}m!}&+!#SRk9!s~$Read!u%+getc!#30o;gm_gz_!u&v=!u&/_!t&q!y2+direct!t'zun!w5k!x86read!y;}s!x:zfread".
Open Scope Z_scope.

Section Open.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** The machine side's open work at the instance. *)
Record gm_open : Prop := {
  op_snprintf1 : GzOpenP.snprintf1_cspec gm_cs gaddr genv gframe;
  op_snprintf3 : GzLibP.snprintf3_cspec gm_cs gaddr genv gframe;
  op_gzclose_w : gzclose_w_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzflush : gzflush_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                 gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzputc : gzputc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzsetparams : gzsetparams_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout
                     gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzputs : gzputs_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_gzfwrite : gzfwrite_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                  gm_i_tout gm_dblocks gm_iblocks genv gframe wr_ok;
  op_case11 : case_stmt gops ghops gfuel gaddr (gzio_gz_stack gm_cs gm_xs) gm_zrd gm_zri gm_d_tin gm_d_tout
                gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe gclient 11 }.

(** GzTop's record at the instance, from the open list. *)
Theorem gm_obligations_of_open : gm_open -> gm_obligations vsnprintf gfuel.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzOblAll ()) [] "##?dp%1p'2g0000S10Q10g001Lp,4CE__p,4RN__p,9vsnprintfp,5gfuelO4f0g002jg004CS11g005RS12g006`S13g0080S14g009CS15g00:R!s~1O2S16g00;aS17O7g00=2Q11Q12Q13Q14Q15Q16Q!sB&>Jg00?eS18!sJ%g00A2S19g00BCS1:Q!tB$CT!t2&Q19Q1:g00DeS1;!u9/g00F>S1<!sO&O1g00GVS1=g00I0S1>g00JHS1?g00KaS1@!sO/M7S1A!s7/NOS1B!s7/OiS1Cg00QAS1D!s?+O>S1E!v['g00RWS1Fg00SkQ!vB$UGS1GO2S1HQ!vJ$VZS1Ig00WnS1Jg00YBS1Kg00ZXS1Lg00[oS1Mg00]ES1Ng00^\S1Og00`4S1P!vT%g00aLS1QOFg00b[Q!vW'!v8%!w%$!t`+Q1FQ!tI$Q1IQ1JQ1KQ1LQ1MQ1NQ1OQ!sy'Q!st&d4!stoeL!stofi!stohA!stoi[!sq5g00k2!sv,5g00lC!{d$GO2!s}Ag00m_g00o1g00oOS1RQ1Rg0104g010YO1!s$&Fg011>!}31!tQ'!|%0Q!{|-Q1=Q1>Q1?Q!{h-Q!{c-Q!{^-Q1CQ!{T-!uE,4Q1G!u;;g012a!#3q<f8O4g014;!#4<Df7f6O6g015Vg016og018H!s]=O3g019_!sGB;5!sGB<N!sGB=i!sG?f5f4f3f2f1g01?B!srB@[!sGBB2!sGBCJ!vgEg01De!wY>7O4S1SO5g01F>!suEQ!sR&GZ!sRMI7!sRMJT!sRMKo!sRMMJ!sRJf0Oci203C11pB0120i212FW!s2$1i222PS!s2$2i232SP!s2$3i242PC!s2$4i252FL!s2$5i262C!sb%6i272S3!s2$7i282S!t-%8f8f7f6!yQ,f0O9i29<op_!to'1i2:!s6/3i2;<op_gzclose_wi2<:!s6$flushi2=9!s4$putci2>>!s3$setparamsi2?!sE+si2@;!s`%writei2A9op_case11n010!s#$19112912:12;12<12=12>12?12@12Ai2B1H!uB$Bo").
Qed.

End Open.

(** The issued row at the instance, from the machine side's open list (every ceiling and run draw), the model
    side's HRUN and the named initial-fs premise NAME_OK (GzHalts' hypotheses). *)
Definition gzio_halts_plain_open (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) :=
  fun (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open vsnprintf gfuel) HRUN NAME_OK =>
    gzio_halts_plain_gm vsnprintf gfuel (fun CE__ RN__ => gm_obligations_of_open vsnprintf gfuel (OPEN CE__ RN__))
      HRUN NAME_OK.
