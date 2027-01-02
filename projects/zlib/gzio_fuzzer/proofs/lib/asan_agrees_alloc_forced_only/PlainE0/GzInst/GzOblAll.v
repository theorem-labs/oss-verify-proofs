(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzStackTable HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzObl GzOblRead GzOblLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzLibP GzOpenP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOblAll () := KReplay.lz_vm "##w6I;9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only7PlainE06GzInst8GzOblAll4Open7gm_open00C:!t;v9GzModelsL>gm_obligationsC9!t<g3GzP7GzOpenP?snprintf1_cspecI!t0h!u>&4GzSt3GSt00C!s~t4gptr!t}p5GzEnv3gcl!xF~!xF%5gm_cs!v3u5gaddrC!v4u4genv!s~v6gframe!{?m6GzLib!{>,3!{>%!t/i2Gz;GzContracts>gzclose_w_stmt!u;jLib5Image5psegs!zH~elsL3GDS!t1~!t1%IS!xOlD9DrvGzDefs5ggop!v>~!v>$;gm_strerror!t9~elsL:gm_d_init2!t8~elsL<!t8$deflate!uL~!uL,reset!wq~!wq'd_param!y+~!y+$8!t9$end!v[~!v['i!y%~!y%1i_in!y%~!y%0i!y%~!y%,8!t8$end!#8Nw7!sc$pc!#53kH<GzStackTable=!se$stack_of!#?x~!#?x%x!|E~!|E$6gm_zrd!t4~!t4,i!~a~!~a,tin!t6~elsL9!t6%ou!|:~!|:-!uG~!uG-i!uG~!uG+:gm_dblocks!#5#~!#5#&!t8&!#IJtwr_ok!#4ow<gzflush!#F=m!t02;gzputc!t/}@gzset!#>3$!u=~!u=$!t/~=gzfwrite!#JhnGzH;HarnessDefs9cas!t-r!#H\/hops!#;Q~_gz!#;T$!#Q>u7gclientK47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3K!u^rTopFgz_machine!#\G-01!#5xw!#^t$Lib<gm_ob_gzopen!t9~Lib=!t9'clos!#FHx5!t:$!#`&$_zrd_keep!t8~!t8+i!t8~!t8$!wn+tell!t6~;!t6'e!#FWy!vW0gzoff!#K3z!t8%@!z4,earerr!uL~!uL+rewi!#Q9y!t82buffer!z7~!z7+seek!t6~!~|+!#Zo~zOblRead!uK+getc!#5L~ib;gm_gz_!uL~!uL+=!uL/_!t;~Read!z@+direct!t<~!t<0un!wy|!y56read!zI~!zI3s!y7~!y70fread".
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
  ltac2:(KReplay.run1z (kr_t_GzOblAll ()) [] "##?dp%1p'2g0000S10Q10g001]p,4CE__p,4RN__p,9vsnprintfp,5gfuelO4f0g003Kg004mS11g006ES12g007\S13g0095S14g00:ZS15g00<2!s~1O2S16g00=JS17O7g00>dQ11Q12Q13Q14Q15Q16Q!sB&@Eg00AiS18!sJ%g00C?S19g00DbS1:Q!tB$FE!t2&Q19Q1:g00G_S1;!u9/g00IJS1<!sO&O1g00K4S1=g00L`S1>g00NJS1?g00P5S1@!sO/Q]S1A!s7/SGS1B!s7/U3S1Cg00V]S1D!s?+O>S1E!v['g00XES1Fg00YbQ!vB$[GS1GO2S1HQ!vJ$\lS1Ig00^RS1Jg00`8S1Kg00a`S1Lg00cIS1Mg00e1S1Ng00fZS1Og00hDS1P!vT%g00inS1QOFg00kFQ!vW'!v8%!w%$!t`+Q1FQ!tI$Q1IQ1JQ1KQ1LQ1MQ1NQ1OQ!sy'Q!st&lh!stonI!stooo!stn11P!sto33!sq5g014S!sv,5g015m!{d$GO2!s}Ag017Rg018mg019KS1RQ1Rg01:0g01:UO1!s$&Fg01;:!}31!tQ'!|%0Q!{|-Q1=Q1>Q1?Q!{h-Q!{c-Q!{^-Q1CQ!{T-!uE,4Q1G!u;;g01<f!#3q<f8O4g01>Q!#4<Df7f6O6g01@=g01Agg01C!s]>O3g01E9!sGBF`!sGBHJ!sGBJ6!sG?f5f4f3f2f1g01K!t;CM!t;CO2!sGBP[!vgEg01RG!wY>7O4S1SO5g01T1!suEQ!sR&U^!sRMWL!sRMY:!sRMZf!sRM\R!sRJf0Oci203C11pB0120i212FW!s2$1i222PS!s2$2i232SP!s2$3i242PC!s2$4i252FL!s2$5i262C!sb%6i272S3!s2$7i282S!t-%8f8f7f6!yQ,f0O9i29<op_!to'1i2:!s6/3i2;<op_gzclose_wi2<:!s6$flushi2=9!s4$putci2>>!s3$setparamsi2?!sE+si2@;!s`%writei2A9op_case11n010!s#$19112912:12;12<12=12>12?12@12Ai2B1H!uB$Bo").
Qed.

End Open.

(** The issued row at the instance, from the machine side's open list (every ceiling and run draw), the model
    side's HRUN and the named initial-fs premise NAME_OK (GzHalts' hypotheses). *)
Definition gzio_halts_plain_open (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) :=
  fun (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open vsnprintf gfuel) HRUN NAME_OK =>
    gzio_halts_plain_gm vsnprintf gfuel (fun CE__ RN__ => gm_obligations_of_open vsnprintf gfuel (OPEN CE__ RN__))
      HRUN NAME_OK.
