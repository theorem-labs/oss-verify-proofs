(** * GzI.IInstRSi — the inflate side of gzio's PLAIN gz_ops instance at the full relation, over GzI/IRealS's istate
(* reloc_lits: moved to the unpatched link (             ) *)
      (       , gzio H1d; the wrappers of D1p / D3p and the stream relation's laws)

    - [zriPI m S i]: GzI/IInstRS's [zriSP] at istate's projections (the model stream and state, the block, the window's
      address, 0 when inflate has not allocated it), a window handle is never at address 0, and (zlib 1.4, unit-d
      A2) the model state's wbits is 15;
    - [zriPI_keep] (GzContracts.zri_keep_law) and [zriPI_frame] (the frame hypothesis GzR / GzP take), from
      GzI/IRepSK;
    - [ireset_spec_P]: R0's [GzReadCallsG.ireset_spec] at the instance, from GzI/IResetP.ireset_rawP;
    - [iend_spec_P]: R0's [GzReadCalls.iend_spec] at the instance, from GzI/IEndP.iend_rawPW / iend_rawP0.
    The instance's gops is any whose inflateReset / inflateEnd are IRealS's ([GI_RESET] / [GI_END]) and whose [gret]
    is [mret]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK IInstRS IResetM IResetP IEndP IRealS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section InstI.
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
Hypothesis FREE : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_push : law_push psegs addr env.
Hypothesis L_pop : law_pop psegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x5f000.
Hypothesis L_lo : law_lo_img env 0x5f000.
Hypothesis L_sp : law_sp_bound env.
Hypothesis STK_END : 32 <= end_stack /\ 16 + cstack_of CFree <= end_stack.
(** 1.4: inflateReset makes a 32-byte frame *)
Hypothesis STK_RESET : 32 <= reset_stack.

Definition win_addr (i : istate ptr) : Z := match ii_w i with Some w => addr w | None => 0 end.

(** 1.4: the model state's wbits is reqbits, 15 (inflateReset frees the window when they differ, which the model never
    does; inflateInit2 sets 15 and inflate keeps it, GzI/IRealSWb / IRealSL) *)
Definition zriPI (m : mem) (S : Z) (i : istate ptr) : Prop :=
  zriSP m S (ii_z i) (ii_x i) (addr (ii_s i)) (win_addr i) /\ (forall w, ii_w i = Some w -> addr w <> 0)
  /\ is_wbits (ii_x i) = 15.

Lemma zriPI_keep : zri_keep_law psegs addr zriPI iblocks.
Proof.
  intros m m' S i (H & WN) K. split; [| exact WN].
  unfold iblocks, fp_of, ZSTREAM_PUB, ZSTREAM_SIZE in K. cbn [map fst snd] in K.
  eapply srepS_keep; [exact H| exact K| left; reflexivity| right; left; reflexivity|].
  intros NZ. unfold win_addr in NZ |- *. revert NZ. destruct (ii_w i) as [w|]; intros NZ;
    [right; right; left; reflexivity| exfalso; apply NZ; reflexivity].
Qed.

Lemma zriPI_frame : forall W m m' S i, zriPI m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zriPI m' S i.
Proof.
  intros W m m' S i (H & WN) MU WM D1 D2. split; [| exact WN].
  unfold iblocks, fp_of, ZSTREAM_PUB, ZSTREAM_SIZE in *. cbn [map fst snd] in D2.
  inversion D2 as [|? ? Dst DW]; subst. cbn [fst snd] in Dst.
  eapply srepS_frame; [exact H| exact MU| | |].
  - exact D1.
  - unfold SIZEOF_inflate_state in Dst.
    change IS_SIZE_S with 7176. replace 7176 with (addr (ii_s i) + 7176 - addr (ii_s i)) at 1 by lia.
    exact Dst.
  - intros NZ. unfold win_addr in NZ |- *. revert NZ DW. destruct (ii_w i) as [w|]; intros NZ DW;
      [| exfalso; apply NZ; reflexivity].
    cbn [map] in DW. inversion DW as [|? ? DW1 _]; subst. cbn [fst snd] in DW1.
    replace (arr_len (is_window (ii_x i))) with (addr w + arr_len (is_window (ii_x i)) - addr w) by lia. exact DW1.
Qed.

Lemma gi_reset_of_eq : forall i : istate ptr, InflateInvCall.UI (ii_x i) ->
  gi_reset_of i = mkIState (rk_upd (rw_upd (ii_x i))) (zrk (ii_x i) (ii_z i)) (ii_s i) (ii_w i).
Proof.
  intros i U. unfold gi_reset_of. rewrite (r_model ivar_ref (ii_x i) (ii_z i) eq_refl (check_of_ui _ U)). reflexivity.
Qed.

(** inflateReset at the instance *)
Lemma ireset_spec_P : GzReadCallsG.ireset_spec psegs gops reset_stack addr zriPI i_tin i_tout iblocks env frame.
Proof.
  unfold GzReadCallsG.ireset_spec. intros O S ni ai no ao i p1 p2 Kx DJ OWN S0.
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
  pose proof ZR as ZR0. unfold zriSP, srepS in ZR0. destruct ZR0 as ((UIs & _) & _).
  (* 1.4: the window, once allocated, is one of the handle's blocks *)
  assert (OWW : win_addr i <> 0 ->
                owned_in addr (O ++ iblocks i) [(win_addr i, win_addr i + arr_len (is_window (ii_x i)))]).
  { unfold win_addr, iblocks. destruct (ii_w i) as [w|]; intros NZ; [| exfalso; apply NZ; reflexivity].
    unfold owned_in. apply Forall_cons; [| apply Forall_nil]. exists (addr w), (addr w + arr_len (is_window (ii_x i))).
    split; [| cbn [fst snd]; lia].
    unfold fp_of. rewrite map_app. apply in_or_app. right. cbn [map]. right. left. reflexivity. }
  eexists _, _. split.
  { rewrite app_nil_r.
    exact (ireset_rawP gops gret_mret addr env frame reset_stack L_mi L_own L_stk L_sep L_heap L_img L_lo L_sp STK_RESET
                       (gi_reset_of i) (O ++ iblocks i) S ni ai no ao (ii_z i) (ii_x i) (addr (ii_s i)) (win_addr i)
                       p1 p2 Kx DJ' OWN' S0 WB OWW). }
  split; [split; [exact ZH| split; [exact ZR| split; [reflexivity| exact KO]]]|].
  intros r s' m' a0' _ (-> & E0 & ZH' & ZR').
  rewrite (gi_reset_of_eq i UIs). split; [exact E0|]. split; [reflexivity|].
  split; [exact ZH'|]. split; [exact ZR'| split; [exact WN| exact WB]].
Qed.

(** inflateEnd at the instance *)
Lemma iend_spec_P : GzReadCalls.iend_spec psegs gops end_stack addr zriPI iblocks env frame.
Proof.
  unfold GzReadCalls.iend_spec. intros O S ni ai ti no ao to i p1 p2 Kx DJ OWN SEP S0 POS.
  rewrite GI_END.
  apply (call_contract_pick env frame _ _ _ _ _ Kx []).
  intros c st m sp a0 a1 a2 a3 a4 a5 a6 a7 (ZH & (ZR & WN & _) & -> & KO).
  pose proof ZR as ZR0. unfold zriSP, srepS in ZR0. destruct ZR0 as ((UIs & _) & _).
  unfold gi_end_of. rewrite (check_of_ui _ UIs).
  unfold iblocks, win_addr in *. destruct (ii_w i) as [w|] eqn:EW.
  - eexists _, _. split.
    { rewrite app_nil_r.
      exact (iend_rawPW gops cstack_of addr env frame end_stack FREE L_mi L_stk L_sep L_own L_push L_pop L_trans L_mono
                        L_above L_heap L_img L_lo L_sp STK_END O S ni ai ti no ao to (ii_z i) (ii_x i) (ii_s i) w p1 p2 Kx
                        (WN w eq_refl) DJ OWN SEP S0 POS). }
    split; [split; [exact ZH| split; [exact ZR| split; [reflexivity| exact KO]]]|].
    intros r s' m' a0' _ H. exact H.
  - eexists _, _. split.
    { rewrite app_nil_r.
      exact (iend_rawP0 gops cstack_of addr env frame end_stack FREE L_mi L_stk L_sep L_own L_push L_pop L_trans L_mono
                        L_above L_heap L_img L_lo L_sp STK_END O S ni ai ti no ao to (ii_z i) (ii_x i) (ii_s i) p1 p2 Kx
                        DJ OWN SEP S0 POS). }
    split; [split; [exact ZH| split; [exact ZR| split; [reflexivity| exact KO]]]|].
    intros r s' m' a0' _ H. exact H.
Qed.

End InstI.
