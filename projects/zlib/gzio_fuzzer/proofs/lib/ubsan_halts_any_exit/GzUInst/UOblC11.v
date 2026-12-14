(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzVprintf UGzPrintf UGzVacateS UGzVacate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require UOblW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUC3 Require UBrSnprintf UBrVsnprintf UPMemmove.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UOblC11 () := KReplay.lz_vm "##cwC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit3GzU9UGzPrintf=gzp!s/$_ok_uI!t#_6GzInst4GzSt3GSt00C!suk4gptr!tk`7GzU!su$UEnv3gcl!tln5gzopsC!tmg;UStackTable?!s_$stack_of_u!t/h8UBudgets3ucs!sxsxs!vrnaddr!toh4UZri4zriU!|FcI9IInstance5i_tin!swn6i_tout!sxn7iblock!xTi!|F$4genv!sum6gframe!swm7gclient!sxm:g_env_laws!zJm:zriU_!ure!|>0wr_okC:!trf7UOblC113C11=uob_gzv!#8r$C47Corelib7Classes?Relation!s6&;reflexivityI!sT,Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!t6EBPreOrder_R!t?&e!sw<;le_preorderK!w6_2Gz;GzContracts5gz_fn0II!szu0K!vZ?1!vx,4Init5Logic3and00!sA82eq!s@49Datatypes4bool!wW>3lebK!scA1!sc<6leb_le!w>v1K!ua;1!t<v2!szv3!szv4!szv5!szv6!szv7!szv8!szv9!szv:!szv;!szv<!szv=!szv>!szv?!szv@!szvA!szvB!szvC!szvD!szvE!szvF!szvG!szvH!szvJ!szvK!szvL!szvM!szvN!szvO!szvP!szvQ!szvR!szvS!szvT!szvU!szvV".
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A budget fact at [ucs] / [uxs], by computation (UObl's). *)
Local Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                           | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

Section C11.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(** the instance's vsnprintf is U6's printf model *)
Hypothesis HVS : forall fmt args, vsnprintf fmt args = gvs_of F_fpglue.FPP_gz fmt args.
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : gptr -> M GSt Z.
Variable gfuel : nat.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variables (d_tin d_tout : DS -> Z).
Variable dblocks : DS -> list (gptr * Z).
Hypothesis ZRD_KEEP : zrd_keep_law usegs gaddr zrd dblocks.
Hypothesis ZRD_FRAME : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (dblocks d)) ->
  zrd b m' S d.
Hypothesis ZRD_WEAK : zrd_weak_law zrd.

Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Local Notation stack_of := (gzio_stack_of_u ucs uxs).
Local Notation iblocks := IInstance.iblocks.
Local Notation i_tin := IInstance.i_tin.
Local Notation i_tout := IInstance.i_tout.

Hypothesis DINIT : dinit2_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.
Hypothesis DEFL : deflate_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.
Hypothesis DRESET : dreset_spec usegs gops gzio_callee_pc_u ucs gaddr zrd d_tin d_tout dblocks genv gframe.

(** vsnprintf's and memmove's calls at the instance (U6). *)
Lemma uc11_vsn : UGzVprintf.vsn_call_u gops gaddr genv gframe (uxs XVsnprintf).
Proof. eapply UBrVsnprintf.br_vsn_call_u; first [ exact HVS | intros; reflexivity | ub_num ]. Qed.

Lemma uc11_mmv : UGzVprintf.mmv_call_u gops gaddr genv gframe (uxs XMemmove).
Proof. eapply UPMemmove.mmv_call_u_ok; first [ intros; reflexivity | exact g_env_laws ]. Qed.

(** gz_error at the instance, the write walks' form (UOblW, under snprintf3 at usegs). *)
Lemma uc11_err2 : gz_error_stmt2 usegs gops gzio_pc_u stack_of gaddr genv gframe.
Proof. eapply UOblW.uw_gz_error2. exact UBrSnprintf.br_snprintf3_ucs. Qed.

(** zlib 1.4: gz_vacate's contract at the instance (GzU/UGzVacate), at UStackTable's budget. *)
Lemma uc11_vac : UGzVacateS.gz_vacate_stmt_u gops gfuel gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks genv gframe
  wr_ok (sk_Gz_vacate_u ucs uxs).
Proof.
  eapply UGzVacate.gz_vacate_ok_u.
  all: first [ solve [intros; reflexivity] | exact g_env_laws | exact g_owned_align | exact ZRD_FRAME | exact zriU_frame
             | exact g_wr_frame
             | solve [eapply UOblW.uob_comp2; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
             | solve [ub_num] ].
Qed.

(** A premise of U2's gzvprintf / gzprintf walks at the instance. *)
Local Ltac c11 :=
  first [ solve [intros; reflexivity]
        | exact g_env_laws | exact g_owned_align | exact ZRD_FRAME | exact zriU_frame | exact ZRD_KEEP
        | exact zriU_keep | exact g_wr_frame | exact uc11_vsn | exact uc11_mmv | exact uc11_err2 | exact uc11_vac
        | solve [eapply UOblW.uob_init; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
        | solve [eapply UOblW.uob_zero; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
        | solve [eapply UOblW.uob_comp2; first [eassumption | exact UBrSnprintf.br_snprintf3_ucs]]
        | solve [ub_num] | eassumption ].

Lemma uob_gzvprintf : gzvprintf_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof.
  eapply UGzVprintf.gzvprintf_ok_u with (vsn_stk := uxs XVsnprintf) (mmv_stk := uxs XMemmove)
                                      (vac_stk := sk_Gz_vacate_u ucs uxs).
  all: c11.
Qed.

Lemma uob_gzprintf : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.
Proof. ltac2:(KReplay.run1z_chk (kr_t_UOblC11 ()) [] "##KFp%1p'2g0000g001Ig002XS10p,2DSQ10g003fg0056p,4CE__!s?'p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>p,5gfuelg006ES11g007fS12g0098S13O2g00:Jp,3zrdg00;Y!t2$tinp,6d_toutg00<hQ10O1g00>9!s0$p,7dblocksg00?K!sD'@^!ui+4RN__!t+$Amg00C>g00DP!sE3p,9ZRD_FRAMEg00Eeg00G:g00HIg00Ihg00JVS14g00K4S15g00KPQ14Q!s1$LEO3Q11Q12Q13g00LjO3S16O4g00N>S17Q17!sP%ORS18!sQ+f0O3O2f0!so$4g00P0g00PKS19g00PeS1:g00QES1;f1f0!u<$QbS1<O3Q15f2f1O2pB1000S1=Q15!sK%Q19Q1:Q1;!sG%Q1<O3S1>!sO%Q1>Q15f3f2!sa'g00RB!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1?!u,%Q1=pB1120!s+$1S1@f0Q!u[-g00RbO3S1Ag00T6!ti$<O2S1B!tw+!sU$A!ty&dO3i221HpB2122Q1?Q!sx6TPO3S1CQ!sk3C!sk,!sf@UdO3S1D!sf4D!sfJW8O3S1E!sf4E!sfJXLO3S1F!sf4F!sfJY`O3S1G!sf4G!sfJ[4O3S1H!sf4H!sfJ\HO3S1I!sf4I!sfJ]\O3S1J!sf4J!sfJ_0O3S1K!sf4K!sfJ`DO3S1L!sf4L!sfJaXO3S1M!sf4M!sfJblO3S1N!sf4N!sfJd@O3S1O!sf4O!sfJeTO3S1P!sf4P!sfJfhO3S1Q!sf4Q!sfJh<O3S1R!sf4R!sfJi!~^$S!sf4S!sfJj!~^$T!sf4T!sfJl!~^$U!sf4U!sfJm!~^$V!sf4V!sfJn!~^$W!sf4W!sfI10!~^$X!sf4X!sfJ1!~^$Y!sf4Y!sf@6!sV46!t>J2\O3S1Z!sf4Z!sfJ40O3S1[!sf4[!sfJ5DO3S1\!sf4\!sfJ6XO3S1]!sf4]!sfJ7lO3S1^!sf4^!sfJ9@O3S1_!sf4_!sfJ:TO3S1`!sf4`!sfJ;hO3S1a!sf4a!sfJ=<O3S1b!sf4b!sfJ>PO3S1c!sf4c!sfJ?dO3S1d!sf4d!sfJA8O3S1e!sf4e!sfJBLO3S1f!sf4f!sf3i231gn01123000V01!s$mi242cfpB0124OKo").
Qed.

End C11.
