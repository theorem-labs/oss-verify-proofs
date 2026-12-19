(** * MgU.GzI.IInstRUiE — inflateReset's and inflateEnd's callee contracts at minigzip's UBSan image MU, over
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
      pc-inflate's MU stream relation (       , H-ubsan U5 (a) (ii), 2026-11-04)

    The second half of GzI/IInstRSi (       , plain) at MU: [ireset_spec_U] / [iend_spec_U] are MgU/GzR's
    [ireset_spec] / [iend_spec] at [usegs] for pc-inflate's [GzI.IInstRUi.zriUI], from the MU ports of GzI/IResetP's
    [ireset_rawP] and GzI/IEndP's [iend_rawPW] / [iend_rawP0] (MgU/GzI/IResetPMU, IEndPMU).  The two alignment facts
    UBSan's inflateReset / inflateEnd check (the stream and the state 8-aligned) come out of the relation itself
    (GzI/IRepS's [isk_invS]: [S mod 8 = 0] for the state, [pv mod 8 = 0] for the stream).  The instance's gops is any
    whose inflateReset / inflateEnd are IRealS's ([GI_RESET] / [GI_END]) and whose [gret] is [mret].  NEW. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK IInstRU IInstRUi IResetM IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import IResetPMU IEndPMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section InstIE.
Context {St DS Cl ptr : Type}.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Variable gops : gz_ops (@M St) ptr DS (istate ptr).
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis GI_RESET : forall i, gi_reset gops i = gi_reset_of i.
Hypothesis GI_END : forall i, gi_end gops i = gi_end_of (gfree gops) i.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (reset_stack end_stack : Z).
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis STK_END : 32 <= end_stack /\ 16 + cstack_of CFree <= end_stack.
(*        2026-11-12, zlib 1.4 (as the plain GzI/IInstRSi in union u5): inflateReset's 32-byte frame *)
Hypothesis STK_RESET : 32 <= reset_stack.

Local Notation zriUI := (zriUI addr).

(** The two alignments UBSan checks, out of the MU relation. *)
Lemma zriSU_align : forall m S z s As W, zriSU m S z s As W -> S mod 8 = 0 /\ As mod 8 = 0.
Proof.
  intros m S z s As W ZR. unfold zriSU, srepS in ZR. destruct ZR as (_ & t & _ & SA).
  pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
  pose proof IV as (A8 & _ & _ & _ & S8 & _). split; [exact S8| exact A8].
Qed.

Lemma gi_reset_of_eqU : forall i : istate ptr, InflateInvCall.UI (ii_x i) ->
  gi_reset_of i = mkIState (rk_upd (rw_upd (ii_x i))) (zrk (ii_x i) (ii_z i)) (ii_s i) (ii_w i).
Proof.
  intros i U. unfold gi_reset_of. rewrite (r_model ivar_ref (ii_x i) (ii_z i) eq_refl (check_of_ui _ U)). reflexivity.
Qed.

(** inflateReset at the instance *)
Lemma ireset_spec_U :
  MgU.GzR.GzReadCallsG.ireset_spec usegs gops reset_stack addr zriUI i_tin i_tout iblocks env frame.
Proof.
  unfold MgU.GzR.GzReadCallsG.ireset_spec. intros O S ni ai no ao i p1 p2 Kx DJ OWN S0.
  rewrite GI_RESET.
  assert (DJ' : disj_all [(S, S + ZSTREAM_SIZE); (addr (ii_s i), addr (ii_s i) + IS_SIZE_S)] Kx).
  { unfold disj_all in *. eapply Forall_impl; [| exact DJ]. intros [a b] D.
    unfold iblocks, fp_of in D. cbn [map fst snd disjoint_from] in D |- *. destruct D as (D1 & D2 & _).
    unfold IS_SIZE_S, ISLayout.isl_SIZE, SIZEOF_inflate_state in *. split; [exact D1|]. split; [exact D2| exact I]. }
  assert (OWN' : owned_in addr (O ++ iblocks i) [(S, S + ZSTREAM_SIZE); (addr (ii_s i), addr (ii_s i) + IS_SIZE_S)]).
  { unfold owned_in in *. inversion OWN as [|? ? Hs _]; subst. apply Forall_cons; [exact Hs|].
    apply Forall_cons; [| apply Forall_nil]. exists (addr (ii_s i)), (addr (ii_s i) + SIZEOF_inflate_state).
    split; [| cbn [fst snd]; change IS_SIZE_S with 7176; unfold SIZEOF_inflate_state; lia].
    unfold fp_of. rewrite map_app. apply in_or_app. right. unfold iblocks. left. reflexivity. }
  apply (call_contract_pick env frame _ _ _ _ _ Kx []).
  intros c st m sp a0 a1 a2 a3 a4 a5 a6 a7 (ZH & (ZR & WN & WB) & -> & KO).
  pose proof ZR as ZR0. unfold zriSU, srepS in ZR0. destruct ZR0 as ((UIs & _) & _).
  destruct (zriSU_align _ _ _ _ _ _ ZR) as [S8 A8].
  (* 1.4: the window, once allocated, is one of the handle's blocks *)
  assert (OWW : win_addr_u addr i <> 0 ->
                owned_in addr (O ++ iblocks i) [(win_addr_u addr i, win_addr_u addr i + arr_len (is_window (ii_x i)))]).
  { unfold win_addr_u, iblocks. destruct (ii_w i) as [w|]; intros NZ; [| exfalso; apply NZ; reflexivity].
    unfold owned_in. apply Forall_cons; [| apply Forall_nil]. exists (addr w), (addr w + arr_len (is_window (ii_x i))).
    split; [| cbn [fst snd]; lia].
    unfold fp_of. rewrite map_app. apply in_or_app. right. cbn [map]. right. left. reflexivity. }
  eexists _, _. split.
  { rewrite app_nil_r.
    exact (ireset_rawP gops gret_mret addr env frame reset_stack L_mi L_own L_stk L_sep L_heap L_img L_lo L_sp STK_RESET
                       (gi_reset_of i) (O ++ iblocks i) S ni ai no ao (ii_z i) (ii_x i) (addr (ii_s i))
                       (win_addr_u addr i) p1 p2 Kx DJ' OWN' S0 S8 A8 WB OWW). }
  split; [split; [exact ZH| split; [exact ZR| split; [reflexivity| exact KO]]]|].
  intros r s' m' a0' _ (-> & E0 & ZH' & ZR').
  rewrite (gi_reset_of_eqU i UIs). split; [exact E0|]. split; [reflexivity|].
  split; [exact ZH'|]. split; [exact ZR'| split; [exact WN| exact WB]].
Qed.

(** inflateEnd at the instance *)
Lemma iend_spec_U : MgU.GzR.GzReadCalls.iend_spec usegs gops end_stack addr zriUI iblocks env frame.
Proof.
  unfold MgU.GzR.GzReadCalls.iend_spec. intros O S ni ai ti no ao to i p1 p2 Kx DJ OWN SEP S0 POS.
  rewrite GI_END.
  apply (call_contract_pick env frame _ _ _ _ _ Kx []).
  intros c st m sp a0 a1 a2 a3 a4 a5 a6 a7 (ZH & (ZR & WN & _) & -> & KO).
  pose proof ZR as ZR0. unfold zriSU, srepS in ZR0. destruct ZR0 as ((UIs & _) & _).
  destruct (zriSU_align _ _ _ _ _ _ ZR) as [S8 A8].
  unfold gi_end_of. rewrite (check_of_ui _ UIs).
  unfold iblocks, win_addr_u in *. destruct (ii_w i) as [w|] eqn:EW.
  - eexists _, _. split.
    { rewrite app_nil_r.
      exact (iend_rawPW gops cstack_of addr env frame end_stack FREE L_mi L_stk L_sep L_own L_push L_pop L_trans L_mono
                        L_above L_heap L_img L_lo L_sp STK_END O S ni ai ti no ao to (ii_z i) (ii_x i) (ii_s i) w p1 p2 Kx
                        (WN w eq_refl) DJ OWN SEP S0 POS S8 A8). }
    split; [split; [exact ZH| split; [exact ZR| split; [reflexivity| exact KO]]]|].
    intros r s' m' a0' _ H. exact H.
  - eexists _, _. split.
    { rewrite app_nil_r.
      exact (iend_rawP0 gops cstack_of addr env frame end_stack FREE L_mi L_stk L_sep L_own L_push L_pop L_trans L_mono
                        L_above L_heap L_img L_lo L_sp STK_END O S ni ai ti no ao to (ii_z i) (ii_x i) (ii_s i) p1 p2 Kx
                        DJ OWN SEP S0 POS S8 A8). }
    split; [split; [exact ZH| split; [exact ZR| split; [reflexivity| exact KO]]]|].
    intros r s' m' a0' _ H. exact H.
Qed.

End InstIE.
