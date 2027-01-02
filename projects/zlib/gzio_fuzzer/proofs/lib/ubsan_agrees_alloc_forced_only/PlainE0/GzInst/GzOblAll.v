(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblAll () := KReplay.lz_vm "##wzI;9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only7PlainE06GzInst8GzOblAll4Open7gm_open00C:!t<w9GzModelsL>gm_obligationsC9!t=h3GzP7GzOpenP?snprintf1_cspecI!t1i!u@&4GzSt3GSt00C!t#u4gptr!u#q5GzEnv3gcl!xK~!xK&5gm_cs!v6v5gaddrC!v7v4genv!t#w6gframe!{Gn6GzLib!{F,3!{F%!t0j2Gz;GzContracts>gzclose_w_stmt!u=kLib5Image5psegs!zO~!zO$3GDS!t2~!t2&IS!xTmD9DrvGzDefs5ggop!vA~!vA%;gm_strerror!t:~!t:$:gm_d_init2!t9~!t9$<!t9$deflate!uN~!uN-reset!wu~!wu+d_param!y1~!y1%8!t:$end!v^~!v^+i!y-~!y-2i_in!y-~!y-1i!y-~!y--8!t9$end!#8]x7!sd$pc!#5?lH<GzStackTable=!sf$stack_of!#@6~!#@6&x!|M~!|M%6gm_zrd!t5~!t5-i!~k~!~k-tin!t7~!t7$9!t7%ou!|B~!|B/!uI~!uI/i!uI~!uI,:gm_dblocks!#53~!#53'!t9&!#Ihuwr_ok!#4{x<gzflush!#FXn!t12;gzputc!t0~@gzset!#>G$!u?~!u?%!t0~s=gzfwrite!#K/oGzH;HarnessDefs9cas!t/s!#Hy/hops!#;c~o_gz!#;f$!#Qcv7gclientK47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3K!u_sTopFgz_machine!#\u-01!#6+x!#_L$Lib<gm_ob_gzopen!t:~lLib=!t:'clos!#Fby5!t;$!#`[$_zrd_keep!t9~!t9,i!t9~!t9%!wr+tell!t7~l;!t7'e!#Fqz!vZ0gzoff!#KQ{!t9%@!z:,earerr!uN~!uN,rewi!#Q\z!t92buffer!z=~!z=,seek!t7~l!#3-'!#[B~!t8$Read!uM+getc!#5X~Lib;gm_gz_!uN~!uN,=!uN/_!t<~!t<$!zF+direct!t=~!t=1un!w}}!y:6read!zO~!zO4s!y<~!y<1fread".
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
  ltac2:(KReplay.run1z (kr_t_GzOblAll ()) [] "##?dp%1p'2g0000S10Q10g001^p,4CE__p,4RN__p,9vsnprintfp,5gfuelO4f0g003Mg0050S11g006IS12g007aS13g009;S14g00:aS15g00<:!s~1O2S16g00=SS17O7g00>nQ11Q12Q13Q14Q15Q16Q!sB&@Pg00B5S18!sJ%g00CLS19g00E0S1:Q!tB$FT!t2&Q19Q1:g00GoS1;!u9/g00I[S1<!sO&O1g00KFS1=g00M3S1>g00N^S1?g00PJS1@!sO/R3S1A!s7/S^S1B!s7/UKS1Cg00W6S1D!s?+O>S1E!v['g00X_S1Fg00Z=Q!vB$[cS1GO2S1HQ!vJ$]IS1Ig00_0S1Jg00`WS1Kg00b@S1Lg00cjS1Mg00eSS1Ng00g=S1Og00hhS1P!vT%g00jSS1QOFg00klQ!vW'!v8%!w%$!t`+Q1FQ!tI$Q1IQ1JQ1KQ1LQ1MQ1NQ1OQ!sy'Q!st&mO!stoo1!stn10X!sto2:!sto3^!sq5g015?!sv,5g016Z!{d$GO2!s}Ag018@g019\g01::S1RQ1Rg01:_g01;DO1!s$&Fg01;i!}31!tQ'!|%0Q!{|-Q1=Q1>Q1?Q!{h-Q!{c-Q!{^-Q1CQ!{T-!uE,4Q1G!u;;g01=V!#3q<f8O4g01?B!#4<Df7f6O6g01@og01BZg01DE!s]=O3g01En!sGBGV!sGBIA!sGBJ!t1@f5f4f3f2f1g01LY!srBND!sGBOm!sGBQW!vgEg01S!t7>f7O4S1SO5g01To!suEQ!sR&V]!sRMXL!sRMZ;!sRM[h!sRM]U!sRJf0Oci203C11pB0120i212FW!s2$1i222PS!s2$2i232SP!s2$3i242PC!s2$4i252FL!s2$5i262C!sb%6i272S3!s2$7i282S!t-%8f8f7f6!yQ,f0O9i29<op_!to'1i2:!s6/3i2;<op_gzclose_wi2<:!s6$flushi2=9!s4$putci2>>!s3$setparamsi2?!sE+si2@;!s`%writei2A9op_case11n010!s#$19112912:12;12<12=12>12?12@12Ai2B1H!uB$Bo").
Qed.

End Open.

(** The issued row at the instance, from the machine side's open list (every ceiling and run draw), the model
    side's HRUN and the named initial-fs premise NAME_OK (GzHalts' hypotheses). *)
Definition gzio_halts_plain_open (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) :=
  fun (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open vsnprintf gfuel) HRUN NAME_OK =>
    gzio_halts_plain_gm vsnprintf gfuel (fun CE__ RN__ => gm_obligations_of_open vsnprintf gfuel (OPEN CE__ RN__))
      HRUN NAME_OK.
