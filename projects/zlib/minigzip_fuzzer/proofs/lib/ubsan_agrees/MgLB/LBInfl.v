(** * MgLB.LBInfl — minigzip's real inflate (GzI/IRealS over GzSt's allocator) meets the gz layer's six inflate
      hypotheses at the live budget (       , 2026-11-03; H_NOMEM P2, note p2-price-2321)

    GzI/ILB's design (       , HNE-1, for gzio's IReal) at IRealS, whose window is [1 << wbits] bytes, not a fixed
    32 KiB.  The states a handle can hold ([iok_M]): the call invariant UI, 8 <= wbits <= 15 (MgLB/LBWb's [WB815]),
    and the stream's totals, adler and data_type in range ([izok]).
    - [ibl_M]: IRealS's [iblocks] (the 7160-byte state block, then the window once inflate allocated it).  UI's window
      shape gives it [2 ^ wbits] or 0 bytes, so at most 32 KiB ([I_BND_M]);
    - [I_INIT_M]: inflateInit2(31) allocates the block (GzI/IInitS's [init31_eq] / [ui_init31]: UI, wbits 15);
    - [I_INFL_M]: inflate at every arm of [gi_inflate_of] (error return; a window already there; none asked; asked
      and granted, at [n] bytes with [n <= 32768] by LBWb's [inflate_p_ask815], which [inflate_p_wl_some] makes the
      window's length; asked and denied, IRealS's [inflate_den]).  UI after by InflateCall's [inflate_p_post] /
      IRealSPost's [inflate_den_post], wbits by LBWb, the stream by their IPOST's [zret_ok]; the message is one of
      zlib's constant strings ([imsg_len]);
    - [I_RESET_M] / [I_RESET_OK_M]: inflateReset keeps the window and the invariant (GzI/IResetM's [r_model],
      [ui_reset]);
    - [I_END_M]: inflateEnd frees the window, then the block (a UI state passes inflateStateCheck).
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBHandle LBWb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate HarnessFacts InflateInvCall InflateInvW InflateCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateWinLenR InflateWinLenSR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS IRealSPost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealP IResetM IInitS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation ZNF := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.ZIface.Z_NO_FLUSH.

(** ** The inflate model in the gz layer's generic form *)

Definition i_init2_M (St ptr : Type) (mal : Z -> Monad.M St (option ptr)) (fre : option ptr -> Monad.M St unit)
    (fresh : ptr -> Z -> Monad.M St (list Z)) : Monad.M St (istate ptr + Z) :=
  gi_init2_of mal fresh.
Definition i_inflate_M (St ptr : Type) (mal : Z -> Monad.M St (option ptr)) (fresh : ptr -> Z -> Monad.M St (list Z))
    (i : istate ptr) (inb : list Z) (ao : Z) : Monad.M St (istate ptr * Z * list Z * Z * option (list Z)) :=
  gi_inflate_of mal fresh i inb ao.
Definition i_reset_M (ptr : Type) (i : istate ptr) : istate ptr := gi_reset_of i.
Definition i_end_M (St ptr : Type) (fre : option ptr -> Monad.M St unit) (i : istate ptr) : Monad.M St Z :=
  gi_end_of fre i.

Definition ibl_M (i : istate gptr) : list (gptr * Z) := iblocks i.

(** A stream in range (what [zcall_ok] asks of the fields inflate keeps, and [zret_ok] gives back). *)
Definition izok (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Definition iok_M (i : istate gptr) : Prop := UI (ii_x i) /\ WB815 (ii_x i) /\ izok (ii_z i).

(** ** Facts of one state *)

Lemma win_bnd : forall s, UI s -> WB815 s -> 0 <= arr_len (is_window s) <= 32768.
Proof.
  intros s ((_ & _ & HW) & _) [W1 W2].
  destruct (is_window_blk s); destruct HW as [E _]; rewrite E; [| lia].
  split; [apply Z.pow_nonneg; lia|]. change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia.
Qed.

Lemma check_of_UI : forall s, UI s -> inflateStateCheck s = false.
Proof.
  intros s ((SR & _) & _). destruct SR as (M & _). unfold inflateStateCheck. apply Bool.orb_false_iff.
  split; apply Z.ltb_ge; lia.
Qed.

Lemma izok_ret : forall r, zret_ok r -> izok (zr_strm r).
Proof. intros r (_ & H1 & H2 & H3 & H4). split; [exact H1| split; [exact H2| split; [exact H3| exact H4]]]. Qed.

Lemma izok_zrk : forall s z, izok z -> izok (IResetM.zrk s z).
Proof.
  intros s [a b c d m] (Z1 & Z2 & Z3 & Z4). unfold izok, IResetM.zrk. cbv zeta. cbn in *.
  destruct (negb (is_wrap s =? 0)); cbn; [| repeat split; lia].
  pose proof (Z.land_ones (is_wrap s) 1 ltac:(lia)) as L. change (Z.ones 1) with 1 in L. rewrite L.
  pose proof (Z.mod_pos_bound (is_wrap s) (2 ^ 1) ltac:(lia)). repeat split; lia.
Qed.

Lemma izc_zcall_ok : forall {ptr} (i : istate ptr) inb ao, izc_ok inb ao = true -> izok (ii_z i) ->
  zcall_ok (izc i inb ao).
Proof.
  intros ptr i inb ao H (H1 & H2 & H3 & H4). unfold izc_ok in H. apply andb_prop in H as [H H5].
  apply andb_prop in H as [H6 H7]. apply Z.ltb_lt in H6. apply Z.leb_le in H7. apply Z.ltb_lt in H5.
  unfold zcall_ok, izc. cbn [zc_input zc_avail_out zc_strm].
  split; [apply Forall_forall; intros b Hb; apply in_map_iff in Hb as (v & <- & _); apply Z.mod_pos_bound; lia|].
  split; [unfold zlength; rewrite length_map; exact H6|].
  split; [lia|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

Lemma post_p : forall ans s zc flush, UI s -> zcall_ok zc -> WCL s ->
  UI (fst (fst (inflate_p ivar_ref ans s zc flush))) /\ IPOST zc (snd (fst (inflate_p ivar_ref ans s zc flush))).
Proof.
  intros ans s zc flush U ZC WC. pose proof (inflate_p_post ivar_ref ans s zc flush U ZC WC) as H.
  destruct (inflate_p ivar_ref ans s zc flush) as [p a]. exact H.
Qed.

(** inflate's message is one of zlib's constant strings (GzI/IRealP's [imsg]). *)
Lemma imsg_len : forall c m, imsg c = Some m -> zlen m <= 4096.
Proof.
  intros c m E. unfold imsg, IRealP.imsg in E.
  repeat match type of E with context [match ?x with _ => _ end] => destruct x end;
    first [discriminate E | injection E as <-; vm_compute; discriminate].
Qed.

(** ** The six hypotheses *)

Lemma I_BND_M : forall i, iok_M i -> (length (ibl_M i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl_M i)
  /\ szsumG (map gpz (ibl_M i)) <= 131072.
Proof.
  intros i (U & WB & _). pose proof (win_bnd _ U WB) as WN. unfold ibl_M, iblocks, SIZEOF_inflate_state.
  destruct (ii_w i) as [w|].
  - split; [cbn [length]; lia|].
    split; [constructor; [cbn [snd]; lia| constructor; [cbn [snd]; lia| constructor]]|].
    unfold szsumG, gpz. cbn [map fold_right fst snd]. lia.
  - split; [cbn [length]; lia|].
    split; [constructor; [cbn [snd]; lia| constructor]|].
    unfold szsumG, gpz. cbn [map fold_right fst snd]. lia.
Qed.

Lemma reset_window : forall s z, arr_len (is_window (fst (fst (inflateReset ivar_ref s z)))) = arr_len (is_window s).
Proof.
  intros s z. destruct (inflateStateCheck s) eqn:CK.
  - unfold inflateReset. rewrite CK. reflexivity.
  - rewrite (IResetM.r_model ivar_ref s z eq_refl CK). cbn [fst]. IResetM.rkp. IResetM.rwp. reflexivity.
Qed.

Lemma I_RESET_M : forall i, ibl_M (i_reset_M gptr i) = ibl_M i.
Proof.
  intros i. unfold i_reset_M, gi_reset_of, ibl_M, iblocks.
  generalize (reset_window (ii_x i) (ii_z i)).
  destruct (inflateReset ivar_ref (ii_x i) (ii_z i)) as [[s z] rc]. cbn [fst ii_s ii_w ii_x]. intros E.
  rewrite E. reflexivity.
Qed.

Lemma I_RESET_OK_M : forall i, iok_M i -> iok_M (i_reset_M gptr i).
Proof.
  intros i (U & WB & ZO). pose proof (check_of_UI _ U) as CK.
  unfold i_reset_M, gi_reset_of. rewrite (IResetM.r_model ivar_ref (ii_x i) (ii_z i) eq_refl CK).
  unfold iok_M. cbn [ii_x ii_z].
  split; [exact (IResetM.ui_reset ivar_ref (ii_x i) (ii_z i) eq_refl CK U)|].
  split; [unfold WB815 in *; IResetM.rkp; IResetM.rwp; exact WB|].
  apply izok_zrk. exact ZO.
Qed.

(** A state inflateInit2 leaves: the reset of [s] at wbits 15, its stream the reset of [z]. *)
Lemma iok_reset_of : forall (s : inflate_state) (z : zstrm) (p : gptr), UI (IResetM.rk_upd (IResetM.rw_upd s)) ->
  is_wbits s = 15 -> izok z -> iok_M (mkIState (IResetM.rk_upd (IResetM.rw_upd s)) (IResetM.zrk s z) p None).
Proof.
  intros s z p U W Z. unfold iok_M. cbn [ii_x ii_z].
  split; [exact U|]. split; [unfold WB815; IResetM.rkp; IResetM.rwp; rewrite W; lia|].
  apply izok_zrk. exact Z.
Qed.

Lemma izok_iz0 : izok iz0.
Proof. unfold izok, iz0. cbn. lia. Qed.

Local Notation G := (gzst gptr GDS (istate gptr)).

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma I_INIT_M : forall X, iroom X -> mspecLS LBUDGET (QIp X) (i_init2_M GSt gptr g_malloc g_free g_fresh)
  (fun r s mo => QIp (match r with inl i => ibl_M i | inr _ => [] end ++ X) s mo /\ (forall i, r = inl i -> iok_M i)).
Proof.
  intros X (XL & XN & XS). unfold i_init2_M, gi_init2_of.
  eapply mspecLS_bind with
    (Q1 := fun r => QIp (match r with inl p => [(p, SIZEOF_inflate_state)] | inr _ => [] end ++ X)).
  { eapply mspecLS_bind.
    { eapply mspecLS_pre; [apply g_malloc_LS; unfold SIZEOF_inflate_state; lia|]. intros s mo H. split; [exact H|].
      apply mal_okP_of; [lia| exact XN| lia| unfold SIZEOF_inflate_state, MAX_INPUT; lia]. }
    intros [p|]; cbn [optz]; apply mspecLS_ret; intros s mo H; exact H. }
  intros [p|rc]; cbv beta iota.
  - eapply mspecLS_bind; [apply g_fresh_LS|]. intros j. cbv beta.
    pose proof (IInitS.init31_facts j) as (_ & _ & _ & W15 & _).
    rewrite (IInitS.init31_eq j). cbv beta iota.
    apply mspecLS_ret. intros s mo H. split; [exact H|]. intros i Ei. injection Ei as <-.
    (* through a lemma at a variable state, so no conversion unfolds [init31_pre j] (its arrays read the oracle) *)
    exact (iok_reset_of (init31_pre j) iz0 p (IInitS.ui_init31 j) W15 izok_iz0).
  - apply mspecLS_ret. intros s mo H. split; [exact H| intros i Ei; discriminate Ei].
Qed.

Lemma I_END_M : forall X i, iok_M i -> mspecLS LBUDGET (QIp (ibl_M i ++ X)) (i_end_M GSt gptr g_free i) (fun _ => QIp X).
Proof.
  intros X i (U & _ & _). unfold i_end_M, gi_end_of. rewrite (check_of_UI _ U). unfold ibl_M, iblocks.
  destruct (ii_w i) as [w|]; cbn [app].
  - eapply mspecLS_seq; [apply (g_free_mid_LS [(ii_s i, SIZEOF_inflate_state)] X w (arr_len (is_window (ii_x i))))|].
    intros _. eapply mspecLS_seq; [apply g_free_LS|]. intros _. apply mspecLS_ret. auto.
  - eapply mspecLS_seq with (R := QIp ((ii_s i, SIZEOF_inflate_state) :: X)); [apply mspecLS_ret; auto|]. intros _.
    eapply mspecLS_seq; [apply g_free_LS|]. intros _. apply mspecLS_ret. auto.
Qed.

(** A new inflate state with the old one's blocks keeps the handle's blocks. *)
Lemma QIp_setz : forall Y (g : G) i i' s mo, s_z (g_strm g) = ZInf i -> ibl_M i' = ibl_M i ->
  QIp (hb ibl_M g ++ Y) s mo -> QIp (hb ibl_M (set_z (ZInf i') g) ++ Y) s mo.
Proof.
  intros Y g i i' s mo Ez Ei H. unfold LBHandle.hb, LBHandle.hpre in *.
  cbn [set_z set_strm g_strm s_z LBHandle.zbl]. rewrite Ez in H. cbn [LBHandle.zbl] in H. rewrite Ei. exact H.
Qed.

(** The window, malloc'd at the head of the live list, joins the state's blocks. *)
Lemma QIp_setz_win : forall Y (g : G) i i' pw n s mo, s_z (g_strm g) = ZInf i -> ii_w i = None ->
  ibl_M i' = [(ii_s i, SIZEOF_inflate_state); (pw, n)] ->
  QIp ((pw, n) :: hb ibl_M g ++ Y) s mo -> QIp (hb ibl_M (set_z (ZInf i') g) ++ Y) s mo.
Proof.
  intros Y g i i' pw n s mo Ez Ew Ei H. unfold LBHandle.hb, LBHandle.hpre in *.
  cbn [set_z set_strm g_strm s_z LBHandle.zbl]. rewrite Ez in H. cbn [LBHandle.zbl] in H.
  unfold ibl_M at 1 in H. unfold iblocks in H. rewrite Ew in H. rewrite Ei. cbn [app] in *.
  eapply QIp_perm; [| exact H]. apply perm_swap.
Qed.

Lemma I_INFL_M : forall Y (g : G) i inb ao, s_z (g_strm g) = ZInf i ->
  mspecLS LBUDGET (LBHandle.hinv ibl_M iok_M Y GZ_READ (Some g)) (i_inflate_M GSt gptr g_malloc g_fresh i inb ao)
    (fun r s mo => (forall m, snd r = Some m -> zlen m <= 4096)
                   /\ LBHandle.hinv ibl_M iok_M Y GZ_READ (Some (set_z (ZInf (fst (fst (fst (fst r))))) g)) s mo).
Proof.
  intros Y g i inb ao Ez. apply hinv_pure. intros YB SH. pose proof (SH g eq_refl) as SHg.
  pose proof SHg as (EM & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8). cbn [LBHandle.hbo].
  pose proof (S8 i Ez) as (U & WB & ZO).
  pose proof (hb_facts ibl_M iok_M I_BND_M _ g SHg) as (HL & HN & HS).
  (* the handle with any new state a handle can hold has the shape *)
  assert (SHN : forall i', iok_M i' -> hshape iok_M GZ_READ (set_z (ZInf i') g)).
  { intros i' Hk. unfold hshape. cbn [set_z set_strm g_strm s_z].
    split; [exact EM|]. split; [exact S1|].
    split; [intros Z0; specialize (S2 Z0); rewrite Ez in S2; discriminate S2|].
    split; [exact S3|]. split; [exact S4|]. split; [intros C; exfalso; apply C; reflexivity|].
    split; [exact S6|]. split; [exact S7|]. intros i0 E. injection E as E. subst i0. exact Hk. }
  (* inflate's results kept by [ifin], at a window [w], from a live list [L] the new handle's blocks cover *)
  assert (FIN : forall L w p, UI (fst p) -> WB815 (fst p) -> zret_ok (snd p) ->
      (forall s mo, QIp L s mo ->
         QIp (hb ibl_M (set_z (ZInf (mkIState (fst p) (zr_strm (snd p)) (ii_s i) w)) g) ++ Y) s mo) ->
      mspecLS LBUDGET (QIp L) (mret (ifin i w p))
        (fun r s mo => (forall m, snd r = Some m -> zlen m <= 4096)
                       /\ LBHandle.hinv ibl_M iok_M Y GZ_READ (Some (set_z (ZInf (fst (fst (fst (fst r))))) g)) s mo)).
  { intros L w [s' zr] U' W' Z' HQ. apply mspecLS_ret. intros s mo H. unfold ifin. cbn [fst snd] in *.
    split; [intros m Em; exact (imsg_len _ _ Em)|].
    apply hinv_some; [exact (HQ s mo H)| exact YB|].
    apply SHN. split; [exact U'| split; [exact W'| exact (izok_ret zr Z')]]. }
  unfold i_inflate_M, gi_inflate_of. destruct (izc_ok inb ao) eqn:EK; cbn [negb].
  2:{ apply mspecLS_ret. intros s mo H. cbn [fst snd]. split; [intros m Em; discriminate Em|].
      apply hinv_some; [exact (QIp_setz Y g i i s mo Ez eq_refl H)| exact YB| apply SHN; exact (conj U (conj WB ZO))]. }
  cbv zeta. set (zc := izc i inb ao).
  assert (ZC : zcall_ok zc) by (apply izc_zcall_ok; assumption).
  assert (WC : WCL (ii_x i)) by (intros E; destruct WB; lia).
  pose proof (post_p None (ii_x i) zc ZNF U ZC WC) as [U0 I0].
  pose proof (inflate_p_wb815 ivar_ref None (ii_x i) zc ZNF WB) as W0.
  pose proof (InflateWinLenR.inflate_p_wl_none ivar_ref (ii_x i) zc ZNF) as L0.
  destruct (ii_w i) as [w|] eqn:Ew.
  { (* a window already there: no new block *)
    apply (FIN (hb ibl_M g ++ Y)); [exact U0| exact W0| exact (proj1 I0)|].
    intros s mo H. apply (QIp_setz Y g i _ s mo Ez); [| exact H].
    unfold ibl_M, iblocks. cbn [ii_s ii_w ii_x]. rewrite Ew, L0. reflexivity. }
  destruct (snd (inflate_p ivar_ref None (ii_x i) zc ZNF)) as [n|] eqn:EA.
  2:{ (* no window asked *)
    apply (FIN (hb ibl_M g ++ Y)); [exact U0| exact W0| exact (proj1 I0)|].
    intros s mo H. apply (QIp_setz Y g i _ s mo Ez); [| exact H].
    unfold ibl_M, iblocks. cbn [ii_s ii_w]. rewrite Ew. reflexivity. }
  pose proof (inflate_p_ask815 ivar_ref None (ii_x i) zc ZNF n WB EA) as NB.
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
    apply room_of; [lia| exact HN| lia| exact YB| lia]. }
  intros [pw|]; cbn [optz app].
  - (* granted: the window joins the state's blocks, at the length the call asked *)
    eapply mspecLS_bind; [apply g_fresh_LS|]. intros jw.
    pose proof (post_p (Some (IB_WINDOW, jorc jw)) (ii_x i) zc ZNF U ZC WC) as [U1 I1].
    pose proof (inflate_p_wb815 ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) zc ZNF WB) as W1.
    pose proof (InflateWinLenSR.inflate_p_wl_some ivar_ref IB_WINDOW (jorc jw) (ii_x i) zc ZNF n EA) as [L1 _].
    apply (FIN ((pw, n) :: hb ibl_M g ++ Y)); [exact U1| exact W1| exact (proj1 I1)|].
    intros s mo H. apply (QIp_setz_win Y g i _ pw n s mo Ez Ew); [| exact H].
    unfold ibl_M, iblocks. cbn [ii_s ii_w ii_x]. rewrite L1. reflexivity.
  - (* denied: the binary's MEM return, no new block *)
    pose proof (inflate_den_post ivar_ref (ii_x i) zc ZNF U ZC WC) as [UD ID].
    pose proof (inflate_den_wb815 ivar_ref (ii_x i) zc ZNF WB) as WD.
    apply (FIN (hb ibl_M g ++ Y)); [exact UD| exact WD| exact (proj1 ID)|].
    intros s mo H. apply (QIp_setz Y g i _ s mo Ez); [| exact H].
    unfold ibl_M, iblocks. cbn [ii_s ii_w]. rewrite Ew. reflexivity.
Qed.

End WithCeiling.
