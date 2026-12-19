
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DSpecsI — the U deflate specs at gz-deflate-arms' invariant, its facts discharged (U-B2 row 16,
    learnings-courier, 2026-10-22)

    The U twin of GzW.DSpecsI: [GzUW.UW_DSpecs] at [dinv] := [GzDA.Br_qz.dinvq] (its U copy [UW_Br_qz]) and the zrd
    flag ([UW_DInstance.zrdf]).  The bridges' facts come from the U path cone: [UW_Br_dinvq] (Br_dpq's dinvq facts),
    [UW_DA_PathBr.dreset_live] and [UW_AI_Core] (the flag's facts).  The deflate theorem is U-B2's closure
    [UW_DA_Close4.deflate_in_g4] (every block arm closed; primitives only).  What
    remains are the env laws and the instance's pcs, stack budgets and model functions (U: free 0x273b0, Z_DENDU,
    Z_DRESETU with its 192-byte budget, Z_DEFLATE_PC). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeI1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_pat.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Path4 UW_DA_PathBr UW_Br_qz UW_Br_dinvq.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require UW_AI_Core.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DReset UW_DInit2c UW_DInstance UW_DEnd UW_DSpecs UW_DA_Close4.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Open Scope Z_scope.

Lemma dinv_st : forall x, dinv x -> ds_status x = 57 \/ ds_status x = 113 \/ ds_status x = 666.
Proof. intros x (_ & P & _). exact (PATG4_st x P). Qed.

Lemma dinv_ok : forall x, dinv x ->
  deflateStateCheck x = false /\ - 2 <= ds_wrap x <= 2 /\ 0 <= ds_level x <= 9 /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768.
Proof.
  intros x ((W & _) & _ & WS & HS & _).
  split; [exact (df_status _ W)|]. split; [exact (df_wrap _ W)|]. split; [exact (df_level _ W)|]. split; assumption.
Qed.

Lemma dinv_zok : forall x, dinv x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x (_ & _ & _ & _ & _ & Z). exact Z. Qed.

Lemma dinv_path : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  defl_pathg4 (zc_input zc) flush (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)
              (DeflateState.set_strm ds (cstrm_of_call zc)).
Proof. intros ds zc flush HI HZ HF HL HA. exact (defl_pathg4_intro ds zc flush HI HZ HF HL HA). Qed.

Lemma dinv_core : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinv x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof.
  intros ds zc flush HI HZ HF HL HA. cbv zeta.
  destruct (deflate_core_dinv ds zc flush HI HZ HF HL HA) as (DI & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & N1 & N2 & O1 & A1 & _ & RC & _).
  change (ds_strm (DeflateState.set_strm ds (cstrm_of_call zc))) with (cstrm_of_call zc) in N1, N2, O1.
  change (cs_input (cstrm_of_call zc)) with (arr_of_list (zc_input zc)) in N1, N2.
  change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
  change (cs_avail_out (cstrm_of_call zc)) with (zc_avail_out zc) in O1.
  rewrite arr_len_of_list in N1, N2. cbn [length Z.of_nat] in O1.
  split; [exact DI|]. split; [exact N1|]. split; [exact N2|]. split; [lia|]. split; [exact A1| exact RC].
Qed.

(** the zrd flag's facts at dinvq: deflateReset's liveness ([DA_PathBr.dreset_live]) and               's
    [AI_Core] facts about deflate *)
Lemma dinvq_reset_live : forall x, dinvq x -> ds_status (fst (deflateReset x)) <> FINISH_STATE.
Proof. intros x H. exact (dreset_live x (proj1 H)). Qed.

Lemma dinvq_live : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status ds <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Proof. intros ds zc flush HI HZ HF HL HA. exact (UW_AI_Core.ai_live ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_fin_all_in : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status ds <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Proof. intros ds zc flush HI HZ HF HL HA. exact (UW_AI_Core.ai_fin_all_in ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_no_se : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status ds <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) <> Z_STREAM_ERROR.
Proof. intros ds zc flush HI HZ HF HL HA. exact (UW_AI_Core.ai_no_stream_error ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_rc4 : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR \/ rc = Z_OK \/ rc = Z_STREAM_END.
Proof. intros ds zc flush _ _ _ _ _. exact (UW_AI_Core.rc4_core _ flush). Qed.

Lemma dinvq_all_in : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  (rc = Z_OK \/ rc = Z_STREAM_END) -> Z.of_nat (length (cs_out_rev (ds_strm x1))) < zc_avail_out zc ->
  cs_next_in (ds_strm x1) = zlength (zc_input zc).
Proof. intros ds zc flush HI HZ HF HL HA. exact (UW_AI_Core.ai_all_in ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_buf_error : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status ds <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].
Proof. intros ds zc flush HI HZ HF HL HA. exact (UW_AI_Core.ai_buf_error ds zc flush (proj1 HI) HZ HF HL HA). Qed.

(** 1.4 (as plain GzW/DSpecsI): deflateReset's gzhead premise at gz's invariant (the kit's dwf: df_gzhead) *)
Lemma dinvq_gz : forall x, dinvq x -> ds_gzhead x = 0.
Proof. intros x [[[W _] _] _]. exact (df_gzhead _ W). Qed.

Section DSpecsI.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** the env laws *)
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_loc : law_frame_local usegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_loimg : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
(** owned blocks are not at address 0 (port-small's GzEnv.g_owned_pos) *)
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
(** free, and the instance's pcs, stack budgets and model functions *)
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Ubsan.s_free).
Hypothesis FREE : free_spec usegs gops cpc_of cstack_of addr env frame.
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis CPC_END : cpc_of CDeflateEnd = Z_DENDU.
Hypothesis STK_END : 32 + cstack_of CFree <= cstack_of CDeflateEnd.
Hypothesis STK_FREE : 0 <= cstack_of CFree.
Hypothesis GEND : forall d, gd_end gops d = gd_end_of (gfree gops) d.
Hypothesis CPC_RESET : cpc_of CDeflateReset = Z_DRESETU.
Hypothesis STK_RESET : Z_DRESET_STACKU <= cstack_of CDeflateReset.
Hypothesis GRESET : forall d, gd_reset gops d = gd_reset_of d.
Hypothesis CPC_DEFL : cpc_of CDeflate = Z_DEFLATE_PC.
Hypothesis STK_DEFL : Z_DEFLATE_IN_STACK <= cstack_of CDeflate.
Hypothesis GDEFL : forall d inb ao flush, gd_deflate gops d inb ao flush = gd_deflate_of d inb ao flush.
Local Ltac dsolve := first [ eassumption | exact dinvq_st | exact dinvq_ok | exact dinvq_reset_q | exact deflate_in_g4
                           | exact dinvq_path | exact dinvq_core | exact dinvq_zok
                           | exact dinvq_reset_live | exact dinvq_live | exact dinvq_fin_all_in | exact dinvq_no_se
                           | exact dinvq_rc4 | exact dinvq_all_in | exact dinvq_buf_error | exact dinvq_gz ].

Theorem dend_spec_i : dend_spec usegs gops cpc_of cstack_of addr (zrdf addr dinvq) dblocks env frame.
Proof. eapply dend_spec_ok; dsolve. Qed.

Theorem dreset_spec_i : dreset_spec usegs gops cpc_of cstack_of addr (zrdf addr dinvq) d_tin d_tout dblocks env frame.
Proof. eapply dreset_spec_ok; dsolve. Qed.

Theorem deflate_spec_i : deflate_spec usegs gops cpc_of cstack_of addr (zrdf addr dinvq) d_tin d_tout dblocks env frame.
Proof. eapply deflate_spec_ok; dsolve. Qed.

End DSpecsI.
