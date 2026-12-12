(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzVprintf UGzPrintf UGzVacateS UGzVacate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UOblW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUC3 Require UBrSnprintf UBrVsnprintf UPMemmove.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UOblC11 () := KReplay.lz_vm "##j]C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzU9UGzPrintf=gzp!s/$_ok_uI!t1i6GzInst4GzSt3GSt00C!t#u4gptr!u#j7GzU!t#$UEnv3gcl!u$x5gzopsC!u%q;UStackTable?!si$stack_of_u!t9r8UBudgets3ucs!t&}xs!wBxaddr!u'r4UZri4zriU!}RmI9IInstance5i_tin!t%x6i_tout!t&x7iblock!y8s!}R$4genv!t#w6gframe!t%w7gclient!t&w:g_env_laws!{Bw:zriU_!v8o!}J0wr_okC:!u-p7UOblC113C11=uob_gzv!#;$$C47Corelib7Classes?Relation!s6&;reflexivityI!sT,Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!t6EBPreOrder_R!t?&e!sw<;le_preorderK!wJi2Gz;GzContracts5gz_fn0II!t+~00K!vn?1!w4,4Init5Logic3and00!sA82eq!s@49Datatypes4bool!wk>3lebK!scA1!sc<6leb_le!wR~n01K!uk;1!tF~n02!t+~n03!t+~n04!t+~n05!t+~n06!t+~n07!t+~n08!t+~n09!t+~n0:!t+~n0;!t+~n0<!t+~n0=!t+~n0>!t+~n0?!t+~n0@!t+~n0A!t+~n0B!t+~n0C!t+~n0D!t+~n0E!t+~n0F!t+~n0G!t+~n0H!t+~n0J!t+~n0K!t+~n0L!t+~n0M!t+~n0N!t+~n0O!t+~n0P!t+~n0Q!t+~n0R!t+~n0S!t+~n0T!t+~n0U!t+~n0V".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_UOblC11 ()) [] "##KFp%1p'2g0000g001Sg002lS10p,2DSQ10g004Dg005^p,4CE__!s?'p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>p,5gfuelg0077S11g008bS12g00:>S13O2g00;Zp,3zrdg00=3!t2$tinp,6d_toutg00>LQ10O1g00?g!s0$p,7dblocksg00AC!sD'B`!ui+4RN__!t+$D9g00ETg00G0!sE3p,9ZRD_FRAMEg00HOg00Ing00KGg00M0g00M^S14g00N<S15g00NXQ14Q!s1$OMO3Q11Q12Q13g00P2O3S16O4g00QPS17Q17!sP%RnS18!sQ+f0O3O2f0!so$4g00SLg00SgS19g00TAS1:g00TaS1;f1f0!u<$U>S1<O3Q15f2f1O2pB1000S1=Q15!sK%Q19Q1:Q1;!sG%Q1<O3S1>!sO%Q1>Q15f3f2!sa'g00U^!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1?!u,%Q1=pB1120!s+$1S1@f0Q!u[-g00V>O3S1Ag00W\!ti$<O2S1B!tw+!sU$A!ty&dO3i221HpB2122Q1?Q!sx6X6O3S1CQ!sk3C!sk,!sf@YTO3S1D!sf4D!sfJ[!xP$E!sf4E!sfJ\PO3S1F!sf4F!sfJ]nO3S1G!sf4G!sfJ_LO3S1H!sf4H!sfJ`jO3S1I!sf4I!sfJbHO3S1J!sf4J!sfJcfO3S1K!sf4K!sfJeDO3S1L!sf4L!sfJfbO3S1M!sf4M!sfJh@O3S1N!sf4N!sfJi^O3S1O!sf4O!sfJk!~r$P!sf4P!sfJlZO3S1Q!sf4Q!sfJn8O3S1R!sf4R!sfJoVO3S1S!sf4S!sfI114O3S1T!sf4T!sfJ2RO3S1U!sf4U!sfJ40O3S1V!sf4V!sfJ5NO3S1W!sf4W!sfJ6lO3S1X!sf4X!sfJ8JO3S1Y!sf4Y!sf@6!sV46!t>J9hO3S1Z!sf4Z!sfJ;FO3S1[!sf4[!sfJ<dO3S1\!sf4\!sfJ>BO3S1]!sf4]!sfJ?`O3S1^!sf4^!sfJA>O3S1_!sf4_!sfJB\O3S1`!sf4`!sfJD:O3S1a!sf4a!sfJEXO3S1b!sf4b!sfJG6O3S1c!sf4c!sfJHTO3S1d!sf4d!sfJJ2O3S1e!sf4e!sfJKPO3S1f!sf4f!sf3i231gn01123000V01!s$mi242cfpB0124OKo").
Qed.

End C11.
