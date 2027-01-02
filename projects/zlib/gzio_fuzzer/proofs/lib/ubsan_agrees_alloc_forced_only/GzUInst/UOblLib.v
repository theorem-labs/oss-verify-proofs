(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UCallees UGzLibP UGzOpenP UGzClose UPCloseR UIBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UBridgesF UBridgesO UBridgesStr UOblRead.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UOblLib () := KReplay.lz_vm "##JuC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzU8UIBridge<iend_spec_okI!t/i6GzInst4GzSt3GSt00C!t#u4gptr!u#j7GzU!t#$UEnv3gcl!u$x5gzopsC!u%q8UBudgets3ucs!u'xaddrC!w-v4genv!t#w=g_owned_align!t0w6gframeK!t%i2Gz;GzContracts9gz_callee06!u3tMem;g_free!~R$I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and!sA:2eq!s@49Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3lebK!scA1!sc<2le!sB<6leb_le!vjkM!s9$U=R!s/%_iface;RFREE_STACK!y,~!y,%<K!wD;1!{Tw9g_mem_i!}dy5g_stk!t$w;g_stack_sep!~dy_perm!u1zown_write!u1{ush!x>zpop!#7~yframe_trans!t0w<!t0'mono!u9~e_above!u9zheap_below!t/r8UOblRead=uo!t4%img3f!t4{;uo_lo!t2x!vI$:g_sp_bound!t,w7g_relroK!#<4;1K!#<m>2!sD=8positive!sKI3!#<b<add".
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A budget fact at [ucs] / [uxs], by computation (UObl's). *)
Local Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                           | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

Section Lib.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : gptr -> M GSt Z.
(** inflateEnd's model: IInstance's (the U top passes eq_refl). *)
Hypothesis GEND : forall i, i_end i = IInstance.gi_end_of g_free i.
Variable gfuel : nat.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variables (d_tin d_tout : DS -> Z).
Variable dblocks : DS -> list (gptr * Z).
Hypothesis ZRD_KEEP : zrd_keep_law usegs gaddr zrd dblocks.
Hypothesis ZRD_FRAME : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (dblocks d)) ->
  zrd b m' S d.

Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Local Notation stack_of := (gzio_stack_of_u ucs uxs).
Local Notation iblocks := IInstance.iblocks.
Local Notation i_tin := IInstance.i_tin.
Local Notation i_tout := IInstance.i_tout.

(** snprintf's two callee contracts at usegs [U6: musl's snprintf on U]. *)
Hypothesis HSNP1 : UCallees.snprintf1_cspec ucs gaddr genv gframe.
Hypothesis HSNP3 : UGzLibP.snprintf3_cspec ucs gaddr genv gframe.

(** A section hypothesis of a U lib walk, at the instance. *)
Ltac ul_hyp :=
  first [ solve [intros; reflexivity]
        | exact g_env_laws | exact g_client_laws | exact UOblRead.uo_law_img | exact g_heap_below | exact g_rd_frame
        | exact g_owned_align | exact g_owned_slack | exact g_mem_inv | exact g_client_sep | exact g_client_sp
        | exact ZRD_FRAME | exact zriU_frame | exact ZRD_KEEP | exact zriU_keep | exact HSNP1 | exact HSNP3
        | solve [eapply g_free_spec; ub_num] | solve [eapply g_malloc_spec; ub_num]
        | solve [eapply UBridgesStr.br_strlen] | solve [eapply UBridgesO.br_open; ub_num]
        | solve [eapply UBridgesO.br_lseek; ub_num] | solve [eapply UBridgesF.br_close_rd; ub_num]
        | solve [ub_num] ].

(** gz_error, both forms (UGzLibP). *)
Lemma uob_gz_error2 : gz_error_stmt2 usegs gops gzio_pc_u stack_of gaddr genv gframe.
Proof. eapply UGzLibP.gz_error_ok2 with (cstack_of := ucs). all: ul_hyp. Qed.

Lemma uob_gz_error : gz_error_stmt usegs gops gzio_pc_u stack_of gaddr genv gframe.
Proof. apply gz_error_stmt2_weak. exact uob_gz_error2. Qed.

(** gzopen (UGzOpenP). *)
Lemma uob_gzopen : gzopen_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UGzOpenP.gzopen_ok_u with (cstack_of := ucs). all: ul_hyp. Qed.

(** inflateEnd at the U instance (U5's UIBridge, at Lib.Image's [usegs], its own). *)
Lemma ul_end : iend_spec Image.usegs gops (ucs CInflateEnd) gaddr zriU iblocks genv gframe.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_UOblLib ()) [] "##4Tp%1p'2g0000g001Qg002jS10p,2DSg004Bg005\p,4CE__!s<$Q10p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>g0075S11g008Qg009j!tc+4RN__O2g00;C!s;6<eQ!s]$>@S12O1g00?b!sM1!uN~!uNB!th%ABS13Q13g00A`g00B;S14g00BUS15g00C5S16f1f0!uF$CRS17O3g00D2S18f2f1O2pB1000S19Q18!sP%Q14Q15Q16!sG%Q17O3S1:!sO%Q1:Q18f3f2!sa'g00DN!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1;Q!u2$Q19pB1120!s+$1S1<f!sz$nS1=!u\%FWS1>!wF$H9!th$7O2S1?!tv+Q!sO$Q1>O!t}'dO3i221HpB2122OAg00HS!xP6J1!s;6KK!s;6Lk!s;6NF!s;6Of!s;6QA!s;6R[g00T=g00U^g00W@!sJ6Xa!s;6ZG!s;6[!tp7]J!s;3p,4GENDg00^fQ18g00_AS1@g00__S1AQ!s%-g00`DO1!s$%S1B!s,%C!w2$2!w2%8g00`iQ1@Q1BO1!wL,S1D!sM/;Q1<f0Q!sb,Q!x,0!sy0!x,%!x$%!s`,D!s`9D!s`;O4OMo").
Qed.

(** gzclose's read arm (UPCloseR, U5's). *)
Lemma uob_gzclose_r : gzclose_r_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof.
  eapply UPCloseR.gzclose_r_ok with (cstack_of := ucs) (end_stack := ucs CInflateEnd) (close_stack := ucs CClose).
  all: first [ ul_hyp | exact ul_end | exact uob_gz_error2 ].
Qed.

Hypothesis HCLOSE_W : gzclose_w_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe wr_ok.

Lemma uob_gzclose : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe wr_ok rd_eof.
Proof. eapply UGzClose.gzclose_ok. all: first [ ul_hyp | exact uob_gzclose_r | exact HCLOSE_W ]. Qed.

End Lib.
