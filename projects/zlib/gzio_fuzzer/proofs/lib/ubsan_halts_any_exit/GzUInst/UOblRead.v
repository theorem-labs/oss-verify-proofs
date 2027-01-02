(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzKeep UReadStmts UPAvail UPLook UPFetch UPSkip UPSkipH UPRead UPApi UPGetc
  UPDirect UPUngetc UPGets UIBridge UPDecomp UIReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require UBridgesF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UOblErrno14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UOblRead () := KReplay.lz_vm "##L0C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit3GzU8UIBridge>iinit2_spec_okI!t#_6GzInst4GzSt3GSt00C!suk4gptr!tk`7GzU!su$UEnv3gcl!tln5gzopsC!tmg8UBudgets3ucs!tonaddrC!v^l4genv!sum=g_owned_align!s~m6gframe!w_sxsK!}6bH<GzStackTable:gz_xcallee02!utjMem=g_malloc!~;$I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and!sA:2eq!s@49Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3lebK!scA1!sc<2le!sB<6leb_l!x_bM!vS$U=R!s/%_iface=RMALLOC_STACK!xn`2Gz;GzContracts9gz_!xk&;K!w2;1!y,m;g_free!y'$!vGv;RFREE!vE~e0<!#3$l9g_mem_i!#4|n5g_stk!svm;g_stack_sep!#5rn_perm!tupown_write!tuqush!wdppop!#:Zoframe_trans!s~m<!s~'mono!t}vabove!t}pheap_below!#<_iOblRead=uo!t&%img3f!t&q;uo_lo!t$n!v'$:g_sp_bound!s{m7g_relroK!#=A;1K!#=z>2!sD=8positive!sKI3!#=o<add!shG1".
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A budget fact at [ucs] / [uxs], by computation (UObl's). *)
Local Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                           | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

(** The allocator's and the deallocator's contracts are closed by their rules only when the goal is that contract
    (its head constant): on the other side goals (arithmetic, laws, the other contracts) those rules can only fail. *)
Local Ltac ur_hd G := lazymatch G with ?f _ => ur_hd f | _ => G end.
Local Ltac ur_on c tac := lazymatch goal with |- ?G => let h := ur_hd G in constr_eq h c; tac end.
Section Img.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The U read walks' [law_img], stated at the plain image's top (0x3f000): UEnv puts lo at or above U's
    GLOBALS_TOP (0x43000). *)
Lemma uo_law_img : forall c s m O sp tp lo, genv c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Proof.
  intros c s m O sp tp lo E. pose proof (g_lo_img c s m O sp tp lo E) as L. pose proof (g_sp_bound c s m O sp tp lo E).
  unfold GLOBALS_TOP in L. lia.
Qed.

(** UIBridge's image laws, at the plain constants (each weaker than UEnv's at GLOBALS_TOP). *)
Lemma uo_heap_img3f : law_heap_img gaddr genv 0x10000 0x3fae0.
Proof.
  intros c s m O sp tp lo E. eapply Forall_impl; [| exact (g_heap_img c s m O sp tp lo E)].
  intros iv H. cbv beta in H. unfold GLOBALS_TOP in H. lia.
Qed.

Lemma uo_lo_img3f : law_lo_img genv 0x3fae0.
Proof. intros c s m O sp tp lo E. pose proof (g_lo_img c s m O sp tp lo E) as L. unfold GLOBALS_TOP in L. lia. Qed.

End Img.

Section Read.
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
(** inflateInit2_ / inflateEnd's models: IInstance's (the U top passes eq_refl). *)
Hypothesis GINIT : i_init2 = IInstance.gi_init2_of g_malloc.
Hypothesis GEND : forall i, i_end i = IInstance.gi_end_of g_free i.
(** inflateReset's model keeps the handle (zlib 1.4's gz_look resets a 'G' handle; the U top passes eq_refl). *)
Hypothesis GRESET : forall i, i_reset i = i.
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

(** gz_error at the U instance [UGzLibP.gz_error_ok, after U6's snprintf3 at usegs]. *)
Hypothesis ERR : gz_error_stmt usegs gops gzio_pc_u stack_of gaddr genv gframe.

(** At Lib.Image's [usegs], UIBridge's own (the U walks state UImage's, the same term). *)
Lemma ur_init2 : iinit2_spec Image.usegs gops (uxs XInflateInit2_) gaddr zriU i_tin i_tout iblocks genv gframe.
Proof.
  (* by name, not by position (the group's top is `Proof.`, so its section-variable arity is the proof's). *)
  ltac2:(KReplay.run1z_chk (kr_t_UOblRead ()) [] "##7Mp%1p'2g0000g001Ig002XS10p,2DSg003fg0056p,4CE__!s<$Q10p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>g006ES11g007Wg008f!tc+4RN__O2g00:5!s;6;Mg00<^S12g00>0S13O1g00?K!sR1!uS~!uSBQ!uL$@cS14Q14g00AAg00A\S15g00B6S16g00BVS17f1f0!uK$C3S18O3g00CSS19f2f1O2pB1000S1:Q19!sP%Q15Q16Q17!sG%Q18O3S1;!sO%Q1;Q19f3f2!sa'g00Co!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1<Q!u2$Q1:pB1120!s+$1S1=f0g00DOS1>!u\%F0S1?!wF$GH!th$8O2S1@!tv+Q!sO$Q1?O!t}'dO3i221HpB2122OAg00Gb!x%~!x%SQ1<Q!u^&I8S1A!u^%JWS1BO1Q!uQ0A!sU$B!uQ/!uL-Ko!z{6MC!s;6NS!s;6Oi!s;6Q:!s;6RP!s;6Sa!s;6U1g00VIg00W`g00Y8!sJ6ZO!s;6[k!s;6]E!s;6^Z!s;3p,5GINITg00_lQ19g00`GS1Cg00`eS1DQ!s%4g00aJS1EO1!s$1S1FQ12Q13!w8%9g00aoQ1C!sb2bLQ!sb1!z@,S1G!sh/!xX%Q!s},!xN1!t<0!xN/!s`,G!s`9G!s`;O4ONo").
Qed.

(** inflateReset's contract at the U instance (GzU/UIReset; plain 1.4: gm_ireset (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzOblRead.v)). *)
Lemma ur_ireset : UPLook.ireset_spec_u gops (uxs XInflateReset) gaddr zriU i_tin i_tout iblocks genv gframe.
Proof.
  eapply (@UIReset.ireset_spec_ok GSt gptr DS gcl gops) with (cstack_of := ucs).
  all: first [ solve [intros; reflexivity] | exact g_owned_align | ur_on constr:(@free_spec) ltac:(solve [eapply g_free_spec; ub_num])
             | exact g_mem_inv | exact g_stk | exact g_stack_sep | exact g_perm | exact g_own_write | exact g_push
             | exact g_pop | exact g_frame_trans | exact g_frame_mono | exact g_frame_above | exact g_heap_below
             | exact uo_heap_img3f | exact uo_lo_img3f | exact g_sp_bound | exact g_relro
             | exact GRESET | solve [split; ub_num] ].
Qed.

(** A section hypothesis of a U read walk, at the instance. *)
Ltac ur_hyp :=
  first [ solve [intros; reflexivity]
        | exact g_env_laws | exact g_client_laws | exact uo_law_img | exact uo_law_img43 | exact g_heap_below
        | exact g_rd_frame | exact ug_errno_cell | exact ug_errno_write | exact ug_errno_ptr
        | exact g_owned_align | exact g_frame_refl | exact g_mem_inv | exact g_client_sep | exact g_client_sp
        | exact ZRD_FRAME | exact zriU_frame | exact ZRD_KEEP | exact zriU_keep | exact ERR | exact ur_init2
        | exact ur_ireset
        | ur_on constr:(@free_spec) ltac:(solve [eapply g_free_spec; ub_num]) | ur_on constr:(@malloc_spec) ltac:(solve [eapply g_malloc_spec; ub_num])
        | solve [eapply g_free_null_spec; ub_num] | solve [eapply g_fresh_spec]
        | solve [eapply UBridgesF.br_read_eof; ub_num]
        | solve [ub_num] ].

Lemma uob_avail : gz_avail_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof.
  eapply UPAvail.gz_avail_ok_u with (read_stack := uxs XRead) (load_stack := sk_Gz_load_u ucs uxs). all: ur_hyp.
Qed.

(** gz_avail's D form (gz_decomp's callee; plain 1.4: gm_availD (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzOblRead.v)). *)
Lemma uob_availD : gz_avail_stmtD usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof.
  eapply UPAvail.gz_avail_okD_u with (read_stack := uxs XRead) (load_stack := sk_Gz_load_u ucs uxs). all: ur_hyp.
Qed.

(** gz_decomp at the U instance (GzU/UPDecomp; plain 1.4: gm_decomp (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzOblRead.v)). *)
Lemma uob_decomp : PDecomp.gz_decomp_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe rd_eof.
Proof. eapply UPDecomp.gz_decomp_ok_u. all: first [ ur_hyp | exact uob_availD ]. Qed.

Lemma uob_look : gz_look_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof.
  eapply UPLook.gz_look_ok with (cstack_of := ucs) (init2_stack := uxs XInflateInit2_)
                                (reset_stack := uxs XInflateReset).
  all: first [ ur_hyp | exact uob_avail ].
Qed.

Lemma uob_fetch : gz_fetch_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UPFetch.gz_fetch_ok_u. all: first [ ur_hyp | exact uob_look | exact uob_decomp ]. Qed.

Lemma uob_skip : UReadStmts.gz_skip_stmt_u gops gfuel (sk_Gz_skip_u ucs uxs) gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe rd_eof.
Proof.
  eapply UPSkip.gz_skip_ok_u with (stack_of := gzio_stack_of_u ucs uxs). all: first [ ur_hyp | exact uob_fetch ].
Qed.

Lemma uob_skiph : UPSkipH.gz_skip_have0_stmt_u gops gfuel (sk_Gz_skip_u ucs uxs) gaddr zrd zriU d_tin d_tout i_tin
  i_tout dblocks iblocks genv gframe rd_eof.
Proof.
  eapply UPSkipH.gz_skip_have0_ok_u with (stack_of := gzio_stack_of_u ucs uxs).
  all: first [ ur_hyp | exact uob_fetch ].
Qed.

Lemma uob_read : gz_read_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof.
  eapply UPRead.gz_read_ok_u with (skip_stack := sk_Gz_skip_u ucs uxs).
  all: first [ ur_hyp | exact uob_fetch | exact uob_skip | exact uob_skiph | exact uob_decomp ].
Qed.

Lemma uob_read0 : gz_read0_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof.
  eapply UPRead.gz_read0_ok_u with (skip_stack := sk_Gz_skip_u ucs uxs).
  all: first [ ur_hyp | exact uob_fetch | exact uob_skip | exact uob_skiph | exact uob_decomp ].
Qed.

Lemma uob_gzread : gzread_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof. eapply UPApi.gzread_ok. all: first [ ur_hyp | exact uob_read ]. Qed.

Lemma uob_gzfread : gzfread_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof. eapply UPApi.gzfread_ok. all: first [ ur_hyp | exact uob_read ]. Qed.

Lemma uob_gzgetc : gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UPGetc.gzgetc_ok. all: first [ ur_hyp | exact uob_read0 ]. Qed.

Lemma uob_gzgetc_ : gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe rd_eof.
Proof. eapply UPGetc.gzgetc__ok. all: first [ ur_hyp | exact uob_read0 ]. Qed.

Lemma uob_gzdirect : gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe rd_eof.
Proof. eapply UPDirect.gzdirect_ok. all: first [ ur_hyp | exact uob_look ]. Qed.

Lemma uob_gzungetc : gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout
  dblocks iblocks genv gframe rd_eof.
Proof.
  eapply UPUngetc.gzungetc_ok with (skip_stack := sk_Gz_skip_u ucs uxs).
  all: first [ ur_hyp | exact uob_look | exact uob_fetch | exact uob_skip | exact uob_skiph ].
Qed.

Lemma uob_gzgets : gzgets_stmt usegs gops gfuel gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe gclient rd_eof.
Proof.
  eapply UPGets.gzgets_ok with (skip_stack := sk_Gz_skip_u ucs uxs).
  all: first [ ur_hyp | exact uob_fetch | exact uob_skip | exact uob_skiph ].
Qed.

End Read.
