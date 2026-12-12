(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblAll () := KReplay.lz_vm "##{nI;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE06GzInst8GzOblAll4Open7gm_open00C:!tA|9GzModelsL>gm_obligationsC9!tBm3GzP7GzOpenP?snprintf1_cspecI!t6n!uJ&4GzSt3GSt00C!t+z4gptr!u1v5GzEnv3gcl!xd~!xd/5gm_cs!vE{5gaddrC!vF{4genv!t+|6gframe!{os6GzLib!{n,3!{n%!t5o2Gz;GzContracts>gzclose_w_stmt!uGpLib5Image5psegs!zr~!zr,3GDS!t7~!t7/IS!xmrD9DrvGzDefs5ggop!vP~!vP-;gm_strerror!t?~!t?,:gm_d_init2!t>~!t>,<!t>$deflate!uX~!uX3reset!x1~!x11d_param!yJ~!yJ-8!t?$end!vm~!vm1i!yG~!yG7i_in!yG~!yG6i!yG~!yG38!t>$end!#9P}7!si$pc!#5{qH<GzStackTable=!sk$stack_of!#AL~!#AL/x!|u~!|u-6gm_zrd!t:~!t:3i!#3E~!#3E1tin!t<~!t<,9!t<%ou!|j~!|j4!uS~!uS4i!uS~!uS2:gm_dblocks!#5o~!#5o0!t>&!#KNzwr_ok!#5_}<gzflush!#H/s!t62;gzputc!t5~!t5$@gzset!#?S$!uI~!uI-!t5~!t5%=gzfwrite!#LrtGzH;HarnessDefs9cas!t4x!#JZ/hops!#<e~!#<e%gz!#<h$!#Sl{7gclientK47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3K!udxTopFgz_machine!#_S-01!#6h}!#b4$Lib<gm_ob_gzopen!t?~!t?+=!t?'clos!#H4~5!t@$!#cH$_zrd_keep!t>~!t>2i!t>~!t>-!x-+tell!t<~!t<%;!t<'e!#HC~!vi1gzoff!#M7~!t>'@!zX,earerr!uX~!uX2rewi!#S[~!t>3buffer!z[~!z[2seek!t<~!t<%!#3`'!#]i~!#]i%OblRead!uW+getc!#6<~!#6<&;gm_gz_!uX~!uX2=!uX/_!tA~!tA,!zd+direct!tB~!tB6un!x9~!yS:read!zm~!zm9s!yU~!yU6fread".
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
  ltac2:(KReplay.run1z (kr_t_GzOblAll ()) [] "##?dp%1p'2g0000S10Q10g001cp,4CE__p,4RN__p,9vsnprintfp,5gfuelO4f0g003Wg005?S11g006]S12g008:S13g009YS14g00;DS15g00<b!s~1O2S16g00>@S17O7g00?`Q11Q12Q13Q14Q15Q16Q!sB&AGg00C1S18!sJ%g00DMS19g00F6S1:Q!tB$G_!t2&Q19Q1:g00I?S1;!u9/g00K0S1<!sO&O1g00L`S1=g00NRS1>g00PBS1?g00R3S1@!sO/SaS1A!s7/UQS1B!s7/WCS1Cg00Y3S1D!s?+O>S1E!v['g00ZaS1Fg00\DQ!vB$]oS1GO2S1HQ!vJ$_ZS1Ig00aFS1Jg00c2S1Kg00d`S1Lg00fOS1Mg00h=S1Ng00ilS1Og00k\S1P!vT%g00mLS1QOFg00njQ!vW'!v8%!w%$!t`+Q1FQ!tI$Q1IQ1JQ1KQ1LQ1MQ1NQ1OQ!sy'Q!st%10R!sto29!sto3e!sto5L!sto75!sq5g018[!sv,5g01:;!{d$GO2!s}Ag01;fg01=Gg01=eS1RQ1Rg01>Jg01>oO1!s$&Fg01?T!}31!tQ'!|%0Q!{|-Q1=Q1>Q1?Q!{h-Q!{c-Q!{^-Q1CQ!{T-!uE,4Q1G!u;;g01AF!#3q<f8O4g01C7!#4<Df7f6O6g01Dig01FYg01HI!s]=O3g01J7!sGBKd!sGBMT!sGBO!uT>O3f5f4f3f2f1g01Q6!srBRf!sGBT!t\CVC!vgEg01X5!wY>7O4S1SO5g01Ye!suEQ!sR&[X!sRM]L!sRM_@!sRMa2!sRMbd!sRJf0Oci203C11pB0120i212FW!s2$1i222PS!s2$2i232SP!s2$3i242PC!s2$4i252FL!s2$5i262C!sb%6i272S3!s2$7i282S!t-%8f8f7f6!yQ,f0O9i29<op_!to'1i2:!s6/3i2;<op_gzclose_wi2<:!s6$flushi2=9!s4$putci2>>!s3$setparamsi2?!sE+si2@;!s`%writei2A9op_case11n010!s#$19112912:12;12<12=12>12?12@12Ai2B1H!uB$Bo").
Qed.

End Open.

(** The issued row at the instance, from the machine side's open list (every ceiling and run draw), the model
    side's HRUN and the named initial-fs premise NAME_OK (GzHalts' hypotheses). *)
Definition gzio_halts_plain_open (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) :=
  fun (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open vsnprintf gfuel) HRUN NAME_OK =>
    gzio_halts_plain_gm vsnprintf gfuel (fun CE__ RN__ => gm_obligations_of_open vsnprintf gfuel (OPEN CE__ RN__))
      HRUN NAME_OK.
