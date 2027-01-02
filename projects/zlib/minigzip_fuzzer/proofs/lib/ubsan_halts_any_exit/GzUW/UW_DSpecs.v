
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DSpecs — pc-deflate's deflate call contracts ([Gz.GzDeflCalls]) for the U instance, from the U
    bridges (U-B2 row 16, learnings-courier, 2026-10-22)

    The U twin of GzW.DSpecs: each statement of [GzDeflCalls] at [usegs], at the instance's stream relation
    ([UW_DInstance.zrd]) and blocks ([UW_DInstance.dblocks]), given the gz_ops record's deflate side as
    [UW_DInstance]'s model functions:
    - [dend_spec_ok]: from t1-uncompress's [UW_DEndBr.dend_bridgeU];
    - [dreset_spec_ok]: from [UW_DBridge.dreset_call];
    - [deflate_spec_ok]: from [UW_DBridgeD.deflate_call].
    The section hypotheses are the plain file's: the env laws, the instance's pcs / stack budgets / model
    functions (the U pcs: free 0x273b0, deflateEnd [Z_DENDU], deflateReset [Z_DRESETU] with its 192-byte budget,
    deflate [Z_DEFLATE_PC]), and the bridges' facts about [dinv] and the deflate theorem. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_defl_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Path4 UW_DReset UW_DInit2c UW_DInstance UW_DBridge
  UW_DBridgeD UW_DEnd UW_DEndBr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section DSpecs.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Ubsan.s_free).
Hypothesis FREE : free_spec usegs gops cpc_of cstack_of addr env frame.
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
(** the state invariant's status (gz-deflate-arms' dinv: [Br_pat.PATG4_st]) *)
Hypothesis DINV_ST : forall x, dinv x -> ds_status x = 57 \/ ds_status x = 113 \/ ds_status x = 666.
(** the instance: deflateEnd's pc and stack budget, gd_end as [DInstance.gd_end_of] with the gz layer's free *)
Hypothesis CPC_END : cpc_of CDeflateEnd = Z_DENDU.
Hypothesis STK_END : 32 + cstack_of CFree <= cstack_of CDeflateEnd.
Hypothesis STK_FREE : 0 <= cstack_of CFree.
Hypothesis GEND : forall d, gd_end gops d = gd_end_of (gfree gops) d.
(** deflateReset and deflate *)
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis DINV_OK : forall x, dinv x ->
  deflateStateCheck x = false /\ - 2 <= ds_wrap x <= 2 /\ 0 <= ds_level x <= 9 /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768.
Hypothesis DINV_RESET : forall x, dinv x -> dinv (fst (deflateReset x)).
(** 1.4 (as plain GzW/DSpecs): deflateReset's contract asks gzhead = 0 ([UW_DBridge.DINV_GZ]) *)
Hypothesis DINV_GZ : forall x, dinv x -> ds_gzhead x = 0.
Hypothesis CPC_RESET : cpc_of CDeflateReset = Z_DRESETU.
Hypothesis STK_RESET : Z_DRESET_STACKU <= cstack_of CDeflateReset.
Hypothesis GRESET : forall d, gd_reset gops d = gd_reset_of d.
Hypothesis HDEFL : deflate_in_stmtg4.
Hypothesis PATH : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  defl_pathg4 (zc_input zc) flush (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)
              (DeflateState.set_strm ds (cstrm_of_call zc)).
Hypothesis CORE : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinv x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Hypothesis DINV_ZOK : forall x, dinv x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
(** the facts zrd's "not finished" flag needs (pc-deflate's commit B): deflateReset's state is live, and
    deflate's (i)-(iii), all_in, buf_error and its four return codes, as [DBridgeD] takes them *)
Hypothesis DINV_LIVE : forall x, dinv x -> ds_status (fst (deflateReset x)) <> FINISH_STATE.
Hypothesis LIVE : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status ds <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Hypothesis FIN_ALL_IN : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status ds <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Hypothesis NO_SE : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status ds <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) <> Z_STREAM_ERROR.
Hypothesis RC4 : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR \/ rc = Z_OK \/ rc = Z_STREAM_END.
Hypothesis ALL_IN : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  (rc = Z_OK \/ rc = Z_STREAM_END) -> Z.of_nat (length (cs_out_rev (ds_strm x1))) < zc_avail_out zc ->
  cs_next_in (ds_strm x1) = zlength (zc_input zc).
Hypothesis BUF_ERR : forall ds zc flush, dinv ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status ds <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].
Hypothesis CPC_DEFL : cpc_of CDeflate = Z_DEFLATE_PC.
Hypothesis STK_DEFL : Z_DEFLATE_IN_STACK <= cstack_of CDeflate.
Hypothesis GDEFL : forall d inb ao flush, gd_deflate gops d inb ao flush = gd_deflate_of d inb ao flush.

Theorem dend_spec_ok : dend_spec usegs gops cpc_of cstack_of addr (zrdf addr dinv) dblocks env frame.
Proof.
  unfold dend_spec, call_contract. intros O S ni ai ti no ao to d b p1 p2 Kx DJ OW.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZH & ZRD & -> & KO) LOSP SP16 FRM.
  apply zrdf_zrd in ZRD.
  rewrite GEND, CPC_END. unfold kx_off in KO. eapply dend_bridgeU; eassumption.
Qed.

Theorem dreset_spec_ok : dreset_spec usegs gops cpc_of cstack_of addr (zrdf addr dinv) d_tin d_tout dblocks env frame.
Proof.
  unfold dreset_spec, call_contract. intros O S ni ai ti no ao to d b p1 p2 Kx DJ OW.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZH & -> & -> & ZRD & -> & KO) LOSP SP16 FRM.
  apply zrdf_zrd in ZRD.
  rewrite GRET, GRESET, CPC_RESET. eapply implM_mono; [eapply dreset_call; first [eassumption | lia]|].
  intros r s' ms' P. eapply gz_post_monoK; [| | exact P]; [intros m' KP; exact KP|].
  intros d' s'' m' a0' _ (A & B & C & D & E & G & L).
  exact (conj A (conj B (conj C (conj D (conj E (conj G (fun _ => L))))))).
Qed.

(** the flag after deflate: b' says the new state is not finished *)
Lemma fin_flag_t : forall x, negb (x =? FINISH_STATE) = true -> x <> FINISH_STATE.
Proof. intros x. destruct (Z.eqb_spec x FINISH_STATE); cbn; [discriminate| intros _; assumption]. Qed.
Lemma fin_flag_t' : forall x, x <> FINISH_STATE -> negb (x =? FINISH_STATE) = true.
Proof. intros x Hx. destruct (Z.eqb_spec x FINISH_STATE); cbn; [contradiction| reflexivity]. Qed.
Lemma fin_flag_f : forall x, negb (x =? FINISH_STATE) = false -> x = FINISH_STATE.
Proof. intros x. destruct (Z.eqb_spec x FINISH_STATE); cbn; [intros _; assumption| discriminate]. Qed.

Theorem deflate_spec_ok : deflate_spec usegs gops cpc_of cstack_of addr (zrdf addr dinv) d_tin d_tout dblocks env frame.
Proof.
  unfold deflate_spec, call_contract. intros O S ni no flush d b inb w p1 p2 Kx HFL HB HW HIN SEPIO DJ OW WSEP.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZH & ZRD & SRC & WIN & -> & -> & INPL & KO) LOSP SP16 FRM.
  destruct ZRD as [ZRD ZL].
  rewrite GRET, GDEFL, CPC_DEFL. eapply implM_mono; [eapply deflate_call; first [eassumption | lia]|].
  intros r s' ms' P. eapply gz_post_monoK; [| | exact P]; [intros m' KP; exact KP|].
  intros [[[d' used] outb] rc] s'' m' a0' _ (A & B & C & D & E & G & H & U & F1 & F2 & F3 & F4 & F5).
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|]. split; [exact E|]. split; [exact G|].
  split; [exact U|].
  exists (negb (ds_status (dd_x d') =? FINISH_STATE)).
  split; [split; [exact H| intros E1; exact (fin_flag_t _ E1)]|].
  split; [intros NF EB; exact (fin_flag_t' _ (F1 NF (ZL EB)))|].
  split; [intros EB' HB'; apply F2; [exact (fin_flag_f _ EB')| destruct HB' as [X|X]; [left; exact (ZL X)| right; exact X]]|].
  split; [apply F3; destruct HB as [X|X]; [left; exact (ZL X)| right; exact X]|].
  split; [exact F4|].
  intros EB X. exact (F5 EB (ZL X)).
Qed.

End DSpecs.
