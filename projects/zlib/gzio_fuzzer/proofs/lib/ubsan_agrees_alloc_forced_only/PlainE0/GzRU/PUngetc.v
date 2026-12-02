(* SPDX-License-Identifier: MIT *)
(** * GzRU.PUngetc: gzungetc (zlib 1.4 gzread.c) on gzio_fuzzer's plain image, its contract

    [gzungetc_ok] is [GzReadContracts.gzungetc_stmt], over GzRU/RUngetc.v's 1.4 segments, GzRU/UngModel.v's split of
    the model, and the contracts of gz_look, gz_fetch and gz_error (section hypotheses: GzR/PLook's [gz_look_ok],
    GzR/PFetch's [gz_fetch_ok], GzP/GzLibP's [gz_error_ok]).  gzungetc does [state->x.pos--] at every push: the
    statement's lower room [- POS_MAX < x.pos] keeps [GzContracts.gz_ok]'s [- POS_MAX <= x.pos] after it, and
    [pu_from] carries gz_step's x.pos conjunct.

    The paths: NULL and a handle not reading (-1, [UngModel.un_notread]); a fresh read handle (x.have = 0, how LOOK)
    calls gz_look first, which returns to 1.4's entry test ([pu_j1]): a serious error with no stall and no output
    buffer gives -1; a read handle has no stall (gz_er's slot 16, (R): [PApi.ER_AG]), so the stall clear is [ret];
    then the pending skip with gz_skip inlined ([pu_loop]: x.have steps, gz_fetch, and the end of the input with
    gz_error(Z_BUF_ERROR, "unexpected end of file") for a gzip member with no error yet, [pu_eoferr]), c < 0
    ([pu_kexit], [pu_past]) and the push ([pu_push]: the byte at the end of out, before x.next, or no room:
    gz_error ([pu_err]) unless a serious error is pending).  Under the empty-read invariant the slide never runs. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RLook RFetch RRead RDecomp14 PAvail
  PFetch PDecomp PRead PApi GlkAny14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzRU Require Import RUngetc UngModel UngErr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** "out of room to push characters" at 0x104ae (1.4's plain image), then "INF\0cli" up to the next word. *)
Lemma pu_lit_noroom : forall m, mem_inv psegs m ->
  cstr psegs m A_MSG_NOROOM msg_no_room /\ ro_bytes psegs A_MSG_NOROOM (gz_bytes (msg_no_room ++ [0]))
  /\ exists sl, ro_bytes psegs (A_MSG_NOROOM + zlen msg_no_room + 1) sl
                /\ (- (A_MSG_NOROOM + zlen msg_no_room + 1)) mod 8 <= Z.of_nat (length sl)
                /\ A_MSG_NOROOM + zlen msg_no_room + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof.
  intros m MI. unfold msg_no_room.
  apply (pd_lit m _ _ (gz_bytes [73; 78; 70; 0; 99; 108; 105]));
    [exact MI| vm_compute; discriminate| vm_compute; discriminate
    | apply ro_bytes_b_sound; vm_compute; reflexivity
    | apply ro_bytes_b_sound; vm_compute; reflexivity
    | vm_compute; discriminate| repeat (apply Forall_cons; [lia|]); apply Forall_nil].
Qed.

Section Ungetc.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs64 : 64 <= stack_of FGzungetc.
Hypothesis Hsl : 32 + stack_of FGz_look <= stack_of FGzungetc.
Hypothesis Hsf : 32 + stack_of FGz_fetch <= stack_of FGzungetc.
Hypothesis Hse : 32 + stack_of FGz_error <= stack_of FGzungetc.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : zri_keep_law psegs addr zri iblocks.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis LOOKC :
  gz_look_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis FETCHC :
  gz_fetch_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis ERRC : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pu_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pu_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pu_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (gunr gops (A:=A)) s Q ms.
Proof. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* The model: the skip loop's arms (1.4: the skip in the state, set_skip14)  *)
(* ------------------------------------------------------------------------- *)

Lemma us_skip_have : forall n (g : G) s Q ms, x_have (g_x g) <> 0 ->
  (if g_skip (gz_skip_have g) =? 0 then evt psegs (Q (gz_skip_have g, 0) s) ms
   else implM psegs (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q ms) ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh H. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply pu_implM_gbind'. apply pu_implM_gret. apply evt_done. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0); [apply pu_implM_gret; exact H| exact H].
Qed.

Lemma us_skip_end : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt psegs (Q (ps_end g', 0) s') ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pu_implM_gbind'. apply pu_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'.
  apply pu_implM_gret. apply evt_done. cbv beta iota. apply pu_implM_gret. exact H'.
Qed.

Lemma us_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt psegs (Q (fst r, 0) s') ms'
                     else implM psegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pu_implM_gbind'. apply pu_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'.
  cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  - apply pu_implM_gret. apply evt_done. cbv beta iota. apply pu_implM_gret. exact H'.
  - apply pu_implM_gret. apply evt_done. cbv beta iota.
    destruct (g_skip g1 =? 0); [apply pu_implM_gret; exact H'| exact H'].
Qed.

(* ------------------------------------------------------------------------- *)
(* Small facts                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma pu_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

(** The handle survives writes that miss what it owns, any input being in [in] ([src_ok]). *)
Lemma pu_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> src_ok g -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Hs Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hs| exact Hmu| exact Hwm| exact HW].
Qed.

(** What a push leaves of what the handle owns. *)
Lemma pu_own_e : forall c (g : G), 0 < g_size g -> zlen (b_data (g_out g)) = 2 * g_size g ->
  own (Some (ug_e c g)) = own (Some g).
Proof.
  intros c g Hs Hl. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, ug_e.
  cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_self g_size g_in g_out g_path g_msg g_strm b_ptr
       b_data].
  rewrite zlen_lset1 by lia. reflexivity.
Qed.

Lemma pu_own_i : forall c (g : G), 0 < x_next (g_x g) <= zlen (b_data (g_out g)) ->
  own (Some (ug_i c g)) = own (Some g).
Proof.
  intros c g Hn. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs, ug_i.
  cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_next g_self g_size g_in g_out g_path g_msg
       g_strm b_ptr b_data].
  rewrite zlen_lset1 by lia. reflexivity.
Qed.

(** A head write keeps the handle's allocations. *)
Lemma pu_own_ps : forall (g : G) k, own (Some (ps_upd g k)) = own (Some g).
Proof. reflexivity. Qed.

Lemma pu_own_end : forall g : G, own (Some (ps_end g)) = own (Some g).
Proof. reflexivity. Qed.

(** gz_used with the 1.4 seek law: x.pos + skip. *)
Lemma pu_used_ps : forall (g : G) k, gz_ok g -> 0 < k <= g_skip g ->
  gz_used (ps_upd g k) = gz_used g.
Proof.
  intros g k Hok Hk. rewrite (gz_used_ok g Hok).
  unfold gz_used, ps_upd. cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip g_seek].
  destruct (Z.eqb_spec (g_skip g - k) 0) as [E|E]; cbn [Z.eqb]; lia.
Qed.

Lemma pu_used_end : forall g : G, gz_ok g -> gz_used (ps_end g) <= gz_used g.
Proof.
  intros g Hok. rewrite (gz_used_ok g Hok). pose proof Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                                                              Hsk & _).
  unfold gz_used, ps_end. cbn [set_past set_skip14 set_seek set_skip set_x g_x x_pos g_skip g_seek Z.eqb]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A ch : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzungetc.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis Hch : in_int ch.
Hypothesis HU : gz_used g0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : option G * Z => own (fst r))
                       (fun r s' m' a0' => res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                                             (Some g0) 0 A r s' m' a0' /\ rd_ok rd_eof (fst r) s')).

Lemma pu_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pu_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite pu_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** In gzungetc's body: what the gz layer owns at the frame's sp, the client framed since the entry, the frame,
    the handle. *)
Definition pu_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -32)) tp lo /\ frame c sE st mE m sp []
  /\ gun_frame m sp ra s0 s1 s2 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st.

Lemma pu_stk : forall st m g, pu_inv st m g -> stk psegs m lo (bv_unsigned sp + -32) /\ mem_inv psegs m.
Proof.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pu_sp' in S.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

(** [env] at gzungetc's entry sp (its frame is stack again). *)
Lemma pu_env_sp : forall st m g, pu_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g Hinv. destruct (pu_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & FR & _). laws.
  unfold gun_frame in FR.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 32 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite pu_sp'; lia)
           ltac:(rewrite pu_sp'; exact STKt)).
Qed.

(** A callee (gz_look, gz_fetch) returned: the invariant for its handle. *)
Lemma pu_call_ret : forall st st' m m' g g',
  pu_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -32)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -32)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  pu_inv st' m' g'.
Proof.
  intros st st' m m' g g' (Henv & Hfr & FR & _) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' Hrok')))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr'
                                            ltac:(rewrite pu_sp'; lia) (fun x H => H))).
  - unfold gun_frame in FR |- *. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx.
    eapply Labove; [exact Hfr'| rewrite pu_sp'; lia| exact I].
Qed.

Lemma pu_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + GZ_OFF_STRM)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE, GZ_OFF_STRM in *; lia| exact I].
Qed.

Lemma pu_munch_184 : forall m m', munch [(A, A + GZ_OFF_STRM)] m m' -> munch [(A, A + 184)] m m'.
Proof.
  intros m m' MU. eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. unfold GZ_OFF_STRM. split; [lia| exact I].
Qed.

(** A head write (or none) between calls: the invariant for the new handle. *)
Lemma pu_inv_head : forall st m m' g g', pu_inv st m g -> munch [(A, A + GZ_OFF_STRM)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> gun_frame m' sp ra s0 s1 s2 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> pu_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pu_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' Hrok')))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr1
                                            ltac:(rewrite pu_sp'; lia) (fun x H => H))).
Qed.

(** A segment that writes nothing: the invariant carries over. *)
Lemma pu_inv_same : forall st m m' g, pu_inv st m g -> munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  gun_frame m' sp ra s0 s1 s2 -> pu_inv st m' g.
Proof.
  intros st m m' g Hinv MU WM MI FR. pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pu_inv_head; [exact Hinv| | exact WM| exact MI| exact FR| | exact Her| exact Hm| exact Hrok| reflexivity].
  - eapply munch_weaken; [|exact MU]. intros x _. exact I.
  - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    apply Forall_forall. intros iv _. exact I.
Qed.

(** gzungetc's return (after writes inside what the handle owns, or none): the contract's post. *)
Lemma pu_exit : forall st m m' g g' r W (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pu_inv st m g -> munch W m m' -> sub_fp W ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) ->
  wmono psegs m m' -> mem_inv psegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 ->
  Z.min 0 (x_pos (g_x g0)) - 1 <= x_pos (g_x g') -> - 2 ^ 63 <= r < 2 ^ 63 -> frm0 fc ->
  Q (Some g', r) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g g' r W t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU Hsub WM MI Hgf' Her' Hm' Hrok' Eo
         Hused Hfd' Hxp' Hr Hfc.
  pose proof (pu_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _). laws.
  destruct (Lown c st m m' _ sp tp lo Hsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [|exact Hrok'].
  unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact Hgf']|].
  split; [lia|]. split; [|exact (pf_api_read g' Her' Hm')].
  split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| exact Hxp'].
Qed.

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition pu_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** The return right after a segment that writes nothing: the handle as it is. *)
Lemma pu_exit_same : forall st m m' g (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' -> gz_used g <= gz_used g0 -> pu_from g ->
  frm0 fc ->
  Q (Some g, -1) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hused [Hfd0 Hxp0] Hfc.
  pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply (pu_exit st m m' g g (-1) []); [exact Hinv| exact MU| intros x _; exact I| exact WM| exact MI| | exact Her|
                                         exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfd0| lia| lia|
                                         exact Hfc].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
  apply Forall_forall. intros iv _. exact I.
Qed.

(** A read handle's head as [glk_hd] with again 0 (no stall), and back. *)
Ltac pu_glk Hm Hhead GK :=
  pose proof (glk_hd_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK;
  rewrite Hm in GK.

(* ------------------------------------------------------------------------- *)
(* No room: gz_error, -1                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma pu_err : forall (g : G) (st : St) (m : mem) (t0 t1 t2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> x_have (g_x g) <> 0 -> gz_used g <= gz_used g0 -> pu_from g -> frm0 fc ->
  implM psegs (gz_error gops g Z_DATA_ERROR (Some msg_no_room)) st
    (fun g' s' ms' => implM psegs (gret gops (Some g', -1)) s' Q ms')
    (MS (mkR (wz PC_GUN_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) (wz A) (wz (-3))
             (wz A_MSG_NOROOM) a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom psegs)).
Proof.
  intros g st m t0 t1 t2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 F fc Hinv Hs Hh0 Hused [Hfd0 Hxp0] Hfc. laws.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Hfields as (F1 & F2 & _).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F1 Hs) as (pi & Epi & Einp). destruct (F2 Hol) as (po & Epo & Eoutp).
  destruct (Hz1 Hs) as (i & Ezi).
  pose proof Hmem as (_ & _ & _ & Hpath & _).
  pose proof (gz_fp_rlive addr dblocks iblocks g pi po i Hs Epi Epo Ezi) as Efp.
  assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                       (fp_of addr (rerr_rest iblocks g pi po i))).
  { pose proof Hdisj as D. rewrite Efp in D. cbn [ivs_disjoint] in D. destruct D as [D _].
    rewrite Forall_forall in D |- *. intros iv Hiv.
    unfold rerr_rest, fp_of in Hiv. rewrite map_app in Hiv. cbn [map app fst snd] in Hiv.
    assert (Hiv' : In iv ((addr pi, addr pi + zlen (b_data (g_in g))) :: (addr po, addr po + zlen (b_data (g_out g)))
                          :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                          :: fp_of addr (msg_allocs g) ++ fp_of addr (iblocks i))).
    { destruct Hiv as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| right; right; left; exact E|].
      right; right; right. apply in_or_app. right. exact E. }
    pose proof (D iv Hiv') as D'. cbv beta in D'. cbn [fst snd] in D'. exact D'. }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R1.
    cbn [fst snd] in R1. unfold zlen in R1. lia. }
  pose proof (Lperm _ _ _ _ _ _ _ _ (rerr_perm dblocks iblocks g pi po i Hs Epi Epo Ezi) Henv) as Henv'.
  pose proof (ERRC g Z_DATA_ERROR (Some msg_no_room) A_MSG_NOROOM (rerr_rest iblocks g pi po i)
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_DATA_ERROR; lia) Ok18
                ltac:(lia) ltac:(lia) Ok25 ltac:(unfold rerr_rest; cbn [app]; right; right; left; reflexivity) HOr Hmok
                Hmr) as EC.
  cbv zeta in EC. rewrite <- Hfile in EC. unfold call_contract in EC.
  destruct (pu_lit_noroom m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
    eapply EC; [exact Henv'| | rewrite pu_sp'; lia| exact pu_sp_mod| exact Hfc].
    cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Ok24)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  apply pu_implM_gret.
  rewrite ret_pc_even by (unfold PC_GUN_ERR; lia).
  unfold gun_frame in FR.
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pu_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq psegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pu_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  eapply evt_mono.
  { eapply gun_after_err with (A := A) (lo := lo) (P := fun _ : mem => True);
      first [exact FR2 | exact STK2 | exact I | exact MI2 | lia]. }
  intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & STK3 & _).
  pose proof Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  (* env: the frame pops, the order of what is owned back, nothing written *)
  pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 32 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pu_sp'; lia)
                ltac:(rewrite pu_sp'; exact STKt)) as Henv4.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (Permutation_sym (rerr_perm dblocks iblocks (set_msg msg' (set_err err' (set_have have' g))) pi po i
                                    Hs Epi Epo Ezi)) Henv4) as Henv5.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some (set_msg msg' (set_err err' (set_have have' g))))))
                   m2 m3) by (eapply munch_weaken; [|exact MU3]; intros x _; exact I).
  destruct (Lown c s' m2 m3 _ sp tp lo Henv5 MU3' WM3 MI3) as [Henv6 Hfr6].
  pose proof (Lmono c st s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pu_sp'; lia) (fun x H => H))
    as Fr2.
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  split; [exact Henv6|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr6)|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split.
  2: { intros g1 E Hm1. injection E as <-. eapply rd_frame; [exact Hfr2|]. exact (Hrok g eq_refl Hm). }
  assert (Her2 : gz_er (Some (set_msg msg' (set_err err' (set_have have' g))))) by exact (rerr_er g _ Her Hm Herr' Hmo').
  unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
  { assert (Hrel2 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A
                      (set_msg msg' (set_err err' (set_have have' g)))).
    { rewrite Hfile in Hzs, Hz, Hk2, GH2, Hmsg2 |- *.
      exact (rerr_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zri_keeps m m2 g
               (set_msg msg' (set_err err' (set_have have' g))) Z_DATA_ERROR pi po i nxt inp outp start skip ni no ti to
               how eof past rst ao pad0 pad1 p1 p2 Hs Hm Hh0 Eain Epi Epo Ezi Hzs Hfields Hmem Hz Hdisj Hrng Hk2
               Herr' GH2 Hmsg2). }
    assert (Hgf2 : gzh s' m2 A (Some (set_msg msg' (set_err err' (set_have have' g))))).
    { split; [split; [exact Hfile| exact Hrel2]|]. intros g1 E. injection E as <-.
      split; [exact (rerr_ok g _ Z_DATA_ERROR Hgok Herr' ltac:(unfold in_int, Z_DATA_ERROR; lia))| split; lia]. }
    eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf2| exact Eain| exact MU3| exact WM3|].
    apply Forall_forall. intros iv _. exact I. }
  split; [lia|]. split; [|exact (pf_api_read _ Her2 Hm)].
  split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [cbn [set_msg set_err set_have set_x g_mode]; rewrite Hm, Hm0; reflexivity|].
  split; [exact Hfd0|].
  change (gz_used (set_msg msg' (set_err err' (set_have have' g)))) with (gz_used g).
  change (x_pos (g_x (set_msg msg' (set_err err' (set_have have' g))))) with (x_pos (g_x g)). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The push                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma pu_push : forall (g : G) (st : St) (m : mem)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> gz_used g <= gz_used g0 -> pu_from g -> - POS_MAX < x_pos (g_x g) ->
  0 <= ch < 2 ^ 31 -> frm0 fc ->
  implM psegs (un_push gops ch g) st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_PUSH) fc None m (seg_rom psegs)).
Proof.
  intros g st m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 F fc Hinv Hs Hused Hfrom Hp1 Hc Hfc.
  pose proof Hfrom as [Hfd0 Hxp0].
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold POS_MAX in Ok3. unfold in_int in Ok18.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK.
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F2 Hol) as (op & Eop & Eoutp).
  pose proof Hmem as (_ & Mout & _). specialize (Mout Hol).
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (HS30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (Hin_out : In (addr op, addr op + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (op, zlen (b_data (g_out g)))). apply in_owned_out; [exact Hs| exact Eop]. }
  assert (Bo : addr op + zlen (b_data (g_out g)) <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ Hin_out). }
  assert (Ro : 0 < addr op /\ addr op + zlen (b_data (g_out g)) < 2 ^ 63).
  { pose proof Hrng as R. rewrite Forall_forall in R. exact (R _ Hin_out). }
  destruct (ug_push_sep addr dblocks iblocks g op Hs Eop Hdisj) as [DO _].
  (* what a push writes is inside what the handle owns *)
  assert (Hsub : sub_fp [(A, A + GZ_OFF_STRM); (outp, outp + 2 * g_size g)]
                        ((lo, bv_unsigned sp) :: fp_of addr (own (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    pose proof (outside_mem _ _ _ _ Hin_out Hx) as X2.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. split; [clear - X1 Hfile; lia| split; [clear - X2 Eoutp Elo; lia| exact I]]. }
  assert (Hused' : forall g' : G, gz_ok g' -> x_pos (g_x g') = x_pos (g_x g) - 1 -> g_skip g' = g_skip g ->
            gz_used g' <= gz_used g0).
  { intros g' Hok' E1 E2. rewrite (gz_used_ok g' Hok'), E1, E2. rewrite (gz_used_ok g Hgok) in Hused. lia. }
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  - (* the byte at the end of out *)
    rewrite (un_push_e gops ch g Eh0). apply pu_implM_gret.
    pose proof GK as GK0. rewrite Eh0 in GK0.
    eapply evt_mono.
    { eapply gun_push_empty with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1) (ob := gz_bytes (b_data (g_out g)));
        first [exact FR | exact STK | exact GK0 | exact Mout | exact MI |
               (unfold gz_bytes; rewrite length_map; exact Elo) | lazymatch goal with |- _ \/ _ => clear - DO Hfile Eoutp Elo; lia end | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                GH' & U').
    assert (GHm : rw_cells psegs m' A
                    (gz_head (x_have (g_x (ug_e ch g))) (outp + 2 * g_size g - 1) (x_pos (g_x (ug_e ch g)))
                             (g_mode (ug_e ch g)) (g_fd (ug_e ch g)) (addr (fst (g_path (ug_e ch g))))
                             (g_size (ug_e ch g)) (g_want (ug_e ch g)) inp outp (g_direct (ug_e ch g)) how start eof 0
                             (g_level (ug_e ch g)) (g_strategy (ug_e ch g)) rst skip (g_seek (ug_e ch g))
                             (g_err (ug_e ch g)) (msg_addr addr (ug_e ch g)) (pad0_14 (ug_e ch g) pad0) pad1)).
    { apply (glk_hd_to (ug_e ch g)); [exact Hm| exact L16|]. exact GH'. }
    assert (Hf' : gz_fields addr (ug_e ch g) inp outp (outp + 2 * g_size g - 1) start skip ni no how eof 0 rst ao).
    { pose proof (ug_e_fields addr ch g inp outp nxt start skip ni no how eof past rst ao Hfields Hm) as H.
      replace (outp + (g_size g * 2 - 1)) with (outp + 2 * g_size g - 1) in H by lia. exact H. }
    assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out (ug_e ch g))))).
    { unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out b_data].
      rewrite gz_bytes_lset1 by lia. rewrite byte_land255.
      replace (g_size g * 2 - 1) with (2 * g_size g - 1) by lia. exact U'. }
    assert (Elen : zlen (b_data (g_out (ug_e ch g))) = zlen (b_data (g_out g))).
    { unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out b_data].
      apply zlen_lset1. lia. }
    assert (Hrel' : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (ug_e ch g)).
    { rewrite Hfile in Hzs, Hz, GHm, MU |- *. rewrite <- Elo in MU. unfold GZ_OFF_STRM in MU.
      exact (ug_rel_push psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
               m m' g (ug_e ch g) (outp + 2 * g_size g - 1) inp outp start skip ni no ti to how eof 0 rst ao pad0 pad1
               p1 p2 nxt past op Hfields Hmem Hzs Hz Hdisj Hrng Hs Eop Eoutp MU WM GHm U2 Hf' Eain
               eq_refl eq_refl eq_refl Elen eq_refl eq_refl eq_refl eq_refl eq_refl). }
    eapply (pu_exit st m m' g (ug_e ch g) ch); [exact Hinv| exact MU| exact Hsub| exact WM| exact MI'| | | exact Hm|
                                              exact (pu_rd_same g (ug_e ch g) st Hrok eq_refl eq_refl)|
                                              exact (pu_own_e ch g ltac:(lia) Elo)| | exact Hfd0| | lia| exact Hfc].
    + split; [split; [exact Hfile| exact Hrel']|]. intros g1 E. injection E as <-.
      split; [exact (ug_e_ok ch g Hgok Hm Hs Hp1)| split; lia].
    + exact (ug_e_er ch g Her Hm Hs).
    + apply Hused'; [exact (ug_e_ok ch g Hgok Hm Hs Hp1)| reflexivity| reflexivity].
    + unfold ug_e. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos]. lia.
  - destruct (Z.eq_dec (x_have (g_x g)) (g_size g * 2)) as [Efull|Enf].
    + destruct (Z.eq_dec (g_err g) Z_OK) as [Eok|Nok];
        [| destruct (Z.eq_dec (g_err g) Z_BUF_ERROR) as [Ebuf|Nbuf]].
      1, 2: (* no room, no serious error: gz_error, -1 *)
        assert (Hok2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) by (first [left; exact Eok| right; exact Ebuf]);
        rewrite (un_push_full gops ch g Eh0 Efull Hok2); apply pu_implM_gbind';
        eapply implM_evt;
        [ eapply gun_push_full with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
            (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
            (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
            (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g)
            (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
            (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
          first [exact FR | exact STK | exact GK | exact MI | exact Hok2 | lia]
        | intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & Ha &
                      FR1 & STK1 & GH1 & MU1 & WM1 & MI1);
          destruct Ha as (-> & -> & ->);
          pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1;
          eapply pu_err; [exact Hinv1| exact Hs| exact Eh0| exact Hused| exact Hfrom| exact Hfc] ].
      (* no room with a serious error pending: -1, the error kept *)
      rewrite (un_push_keep gops ch g Eh0 Efull Nok Nbuf). apply pu_implM_gbind'. apply pu_implM_gret.
      apply evt_done. cbv beta. apply pu_implM_gret.
      eapply evt_mono.
      { eapply gun_push_keep with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
          (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
          (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
          (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
          (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
          first [exact FR | exact STK | exact GK | exact MI | exact Nok | exact Nbuf | lia]. }
      intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                  _).
      exact (pu_exit_same st m m' g w0 w1 w2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F fc Hinv MU WM MI' Hused Hfrom Hfc).
    + (* the byte before x.next (the slide never runs: x.next = 0 would mean no room) *)
      specialize (Hhv Eh0).
      assert (HH : 0 < x_have (g_x g) < g_size g * 2) by (clear - Eh0 Enf Ok1 Ok2 Hhv; lia).
      assert (Hn0 : x_next (g_x g) <> 0) by lia.
      rewrite (un_push_i gops ch g Eh0 Enf Hn0). apply pu_implM_gret.
      pose proof (F3 Hol (fun _ => Eh0)) as Enxt.
      eapply evt_mono.
      { eapply gun_push_insert with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g)
          (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
          (direct := g_direct g) (jk := g_junk g) (how := how) (ag := g_again g) (start := start) (eof := eof)
          (level := g_level g) (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
          (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1) (ob := gz_bytes (b_data (g_out g)));
          first [exact FR | exact STK | exact GK | exact Mout | exact MI |
                 (unfold gz_bytes; rewrite length_map; exact Elo) | lazymatch goal with |- _ \/ _ => clear - DO Hfile Eoutp Elo; lia end | lia]. }
      intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                  GH' & U').
      assert (GHm : rw_cells psegs m' A
                      (gz_head (x_have (g_x (ug_i ch g))) (nxt - 1) (x_pos (g_x (ug_i ch g)))
                               (g_mode (ug_i ch g)) (g_fd (ug_i ch g)) (addr (fst (g_path (ug_i ch g))))
                               (g_size (ug_i ch g)) (g_want (ug_i ch g)) inp outp (g_direct (ug_i ch g)) how start eof 0
                               (g_level (ug_i ch g)) (g_strategy (ug_i ch g)) rst skip (g_seek (ug_i ch g))
                               (g_err (ug_i ch g)) (msg_addr addr (ug_i ch g)) (pad0_14 (ug_i ch g) pad0) pad1)).
      { apply (glk_hd_to (ug_i ch g)); [exact Hm| exact L16|]. exact GH'. }
      pose proof (ug_i_fields addr ch g inp outp nxt start skip ni no how eof past rst ao Hfields Hm Hs Eh0) as Hf'.
      assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out (ug_i ch g))))).
      { unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out g_x x_next b_data].
        rewrite gz_bytes_lset1 by lia. rewrite byte_land255.
        replace (x_next (g_x g) - 1) with (nxt - 1 - outp) by lia. exact U'. }
      assert (Elen : zlen (b_data (g_out (ug_i ch g))) = zlen (b_data (g_out g))).
      { unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_out g_x x_next b_data].
        apply zlen_lset1. lia. }
      assert (Hrel' : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A (ug_i ch g)).
      { rewrite Hfile in Hzs, Hz, GHm, MU |- *. rewrite <- Elo in MU. unfold GZ_OFF_STRM in MU.
        exact (ug_rel_push psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 m m' g (ug_i ch g) (nxt - 1) inp outp start skip ni no ti to how eof 0 rst ao pad0 pad1
                 p1 p2 nxt past op Hfields Hmem Hzs Hz Hdisj Hrng Hs Eop Eoutp MU WM GHm U2 Hf' Eain
                 eq_refl eq_refl eq_refl Elen eq_refl eq_refl eq_refl eq_refl eq_refl). }
      eapply (pu_exit st m m' g (ug_i ch g) ch); [exact Hinv| exact MU| exact Hsub| exact WM| exact MI'| | | exact Hm|
                                                exact (pu_rd_same g (ug_i ch g) st Hrok eq_refl eq_refl)|
                                                exact (pu_own_i ch g ltac:(lia))| | exact Hfd0| | lia| exact Hfc].
      * split; [split; [exact Hfile| exact Hrel']|]. intros g1 E. injection E as <-.
        split; [exact (ug_i_ok ch g Hgok Her Hm HH Hp1)| split; lia].
      * exact (ug_i_er ch g Her Hm Eh0).
      * apply Hused'; [exact (ug_i_ok ch g Hgok Her Hm HH Hp1)| reflexivity| reflexivity].
      * unfold ug_i. cbn [set_past set_pos set_outb set_out set_xnext set_have set_x g_x x_pos]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The exits                                                                 *)
(* ------------------------------------------------------------------------- *)

(** What follows the pending skip: [un_k]'s continuation. *)
Definition pu_K (r : G * Z) (s' : St) (ms' : machine_state) : Prop := implM psegs (un_k gops ch r) s' Q ms'.

Lemma pu_kexit : forall (g : G) (st : St) (m : mem)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> gz_used g <= gz_used g0 -> pu_from g -> - POS_MAX < x_pos (g_x g) ->
  frm0 fc ->
  pu_K (g, 0) st
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros g st m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 F fc Hinv Hs Hused Hfrom Hp1 Hfc.
  pose proof Hinv as (_ & _ & FR & _). destruct (pu_stk st m g Hinv) as [STK MI].
  unfold in_int in Hch. unfold pu_K.
  rewrite un_k_ok.
  destruct (Z.ltb_spec ch 0) as [Hneg|Hpos].
  - apply pu_implM_gret.
    eapply evt_mono.
    { eapply gun_exit_neg with (A := A) (lo := lo) (P := fun _ : mem => True);
        first [exact FR | exact STK | exact I | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    exact (pu_exit_same st m m' g w0 w1 w2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F fc Hinv MU WM MI' Hused Hfrom Hfc).
  - eapply implM_evt.
    { eapply gun_exit_push with (A := A) (lo := lo) (P := fun _ : mem => True);
        first [exact FR | exact STK | exact I | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                _ & MU1 & WM1 & MI1).
    pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply pu_push; [exact Hinv1| exact Hs| exact Hused| exact Hfrom| exact Hp1| lia| exact Hfc].
Qed.

(** At the end of the input ([PC_GUN_PAST], gz_error's return or straight on): past = 1, skip = 0 written, then
    the c test. *)
Lemma pu_past : forall (g : G) (st : St) (m : mem)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> gz_used g <= gz_used g0 -> pu_from g -> - POS_MAX < x_pos (g_x g) ->
  frm0 fc ->
  pu_K (ps_end g, 0) st
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GUN_PAST) fc None m (seg_rom psegs)).
Proof.
  intros g st m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 F fc Hinv Hs Hused Hfrom Hp1 Hfc.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & _).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK.
  unfold in_int in Hch. unfold pu_K. rewrite un_k_ok.
  (* the head after the two stores, and the handle it is *)
  assert (Hgf' : forall m', munch [(A, A + GZ_OFF_STRM)] m m' -> wmono psegs m m' ->
            rw_cells psegs m' A
              (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                      (g_want g) inp outp (g_direct g) (g_junk g) how (g_again g) start eof 1 (g_level g)
                      (g_strategy g) rst 0 (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
            gzh st m' A (Some (ps_end g))).
  { intros m' MU WM GH'.
    assert (GHm : rw_cells psegs m' A
                    (gz_head (x_have (g_x (ps_end g))) nxt (x_pos (g_x (ps_end g))) (g_mode (ps_end g))
                             (g_fd (ps_end g)) (addr (fst (g_path (ps_end g)))) (g_size (ps_end g)) (g_want (ps_end g))
                             inp outp (g_direct (ps_end g)) how start eof 1 (g_level (ps_end g)) (g_strategy (ps_end g))
                             rst 0 (g_seek (ps_end g)) (g_err (ps_end g)) (msg_addr addr (ps_end g))
                             (pad0_14 (ps_end g) pad0) pad1)).
    { apply (glk_hd_to (ps_end g)); [exact Hm| exact L16|]. exact GH'. }
    assert (Hzs' : rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm (ps_end g))) ti no ao to p1 p2)).
    { rewrite Hfile in Hzs |- *. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
      change (Z.of_nat (cells_size (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2))) with 48.
      cbn [disjoint_from]. rewrite <- Hfile. unfold GZ_OFF_STRM. split; [lia| exact I]. }
    eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m' g (ps_end g) A nxt nxt inp outp start skip 0 ni no no ti to how eof
              past 1 rst ao ao pad0 pad1 p1 p2);
      first [exact Hfile | exact (ps_end_ok g Hgok) | exact HA' | exact HA63 | exact Hfields | exact Hmem | exact Hz
            | exact Hdisj | exact Hrng | exact (pu_munch_184 m m' MU) | exact WM | exact GHm | exact Hzs'
            | exact (ps_end_fields addr g inp outp nxt start skip ni no how eof past rst ao Hfields Hm)
            | exact Eain | reflexivity | lia]. }
  destruct (Z.ltb_spec ch 0) as [Hneg|Hpos].
  - apply pu_implM_gret.
    eapply evt_mono.
    { eapply gun_past_neg with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0)
        (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact FR | exact STK | exact GK | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                GH').
    eapply (pu_exit st m m' g (ps_end g) (-1) [(A, A + GZ_OFF_STRM)]);
      [exact Hinv| exact MU| | exact WM| exact MI'| exact (Hgf' m' MU WM GH')| exact (ps_end_er g Her)| exact Hm|
       exact (pu_rd_same g (ps_end g) st Hrok eq_refl eq_refl)| exact (pu_own_end g)| | exact (proj1 Hfrom)| | lia|
       exact Hfc].
    + intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. split; [clear - X1 Hfile; lia| exact I].
    + pose proof (pu_used_end g Hgok). lia.
    + cbn [ps_end set_past set_skip14 set_seek set_skip set_x g_x x_pos]. pose proof (proj2 Hfrom). lia.
  - eapply implM_evt.
    { eapply gun_past_push with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0)
        (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact FR | exact STK | exact GK | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                GH1 & MU1 & WM1 & MI1).
    pose proof (pu_inv_head st m m1 g (ps_end g) Hinv MU1 WM1 MI1 FR1 (Hgf' m1 MU1 WM1 GH1) (ps_end_er g Her) Hm
                  (pu_rd_same g (ps_end g) st Hrok eq_refl eq_refl) (pu_own_end g)) as Hinv1.
    eapply pu_push; [exact Hinv1| exact Hs| | split; [exact (proj1 Hfrom)| cbn [ps_end set_past set_skip14 set_seek set_skip set_x g_x x_pos];
                                                        exact (proj2 Hfrom)]|
                     cbn [ps_end set_past set_skip14 set_seek set_skip set_x g_x x_pos]; exact Hp1| lia| exact Hfc].
    pose proof (pu_used_end g Hgok). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The end of the input inside a gzip member: gz_error(Z_BUF_ERROR)          *)
(* ------------------------------------------------------------------------- *)

Lemma pu_eoferr : forall (g : G) (st : St) (m : mem) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> x_have (g_x g) = 0 -> g_how g = GZIP -> g_eof g <> 0 ->
  gz_used g <= gz_used g0 -> pu_from g -> - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st
    (fun g' s' ms' => evt psegs (pu_K (ps_end g', 0) s') ms')
    (MS (mkR (wz PC_GUN_PAST) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) (wz A) (wz (-5))
             (wz GDC_MSG_EOF) a3 a4 a5 a6 a7 (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom psegs)).
Proof.
  intros g st m t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv Hsz Hhv0 Ehow Heof0 Hused Hfrom Hp1 Hfc. laws.
  pose proof Hinv as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & _ & _ & _ & _ & _ & _ & _ & Hmok & _).
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [contradiction| exact E]).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (pd_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (pd_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr psegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (ERRC g Z_BUF_ERROR (Some msg_unexpected_eof) GDC_MSG_EOF (pd_own_err dblocks iblocks g) nxt inp outp start
                skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err dblocks iblocks g)
                    (wz (bv_unsigned sp + -32)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (pd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite pu_sp'; lia | exact pu_sp_mod | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite ret_pc_even by (unfold PC_GUN_PAST; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (pd_ge g h e' mg) in *.
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (pd_own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps psegs (pd_kept addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree psegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  assert (T2 : pu_inv s' m' (pd_ge g h e' mg)).
  { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hm _)))))).
    - eapply Lperm; [exact (pd_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite pu_sp'; lia| intros x Hx; exact I]].
    - unfold gun_frame in FR |- *. apply (pa_rw_cells_eq psegs m m' _ _ FR). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite pu_sp'; lia| exact I].
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (pd_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pd_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - intros g1 E Hm1. injection E as <-.
      exact (pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  apply evt_done.
  eapply pu_past; [exact T2| exact Hsz| | exact Hfrom| exact Hp1| exact Hfc'].
  change (gz_used (pd_ge g h e' mg)) with (gz_used g). exact Hused.
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma pu_loop : forall n (g : G) (st : St) (m : mem)
    (x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> 0 < g_skip g -> gz_used g <= gz_used g0 -> pu_from g ->
  - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implM psegs (gz_skip_loop gops gfuel n g) st pu_K
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) (wz (g_skip g)) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_L) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    Hinv Hs Hk Hused Hfrom Hp1 Hfc.
  { cbn [gz_skip_loop]. apply pu_implM_gunr. }
  laws.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold in_int in Ok9, Ok11, Ok18. unfold POS_MAX in *.
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F4 Hm) as (Est & Ehw & Eef & Epa).
  subst skip.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK.
  pose proof (gz_used_ok g Hgok) as Eu. rewrite Eu in Hused. pose proof (gz_used_ok g0) as _.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  - pose proof GK as GK0. rewrite Eh0 in GK0.
    destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + (* gz_fetch, then the loop again *)
      apply us_skip_fetch; [exact Eh0| exact He0|].
      eapply implM_evt.
      { eapply gun_L_fetch with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
          (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
          (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0)
          (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
          first [exact FR | exact STK | exact GK0 | exact MI | lia]. }
      intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & Ha0 &
                  FR1 & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
      pose proof Hinv1 as (Henv1 & _ & _ & Hgf1 & _).
      pose proof (FETCHC g A Eh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
        eapply FC; [exact Henv1| cbv beta; unfold rd_live; exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite pu_sp'; lia| exact pu_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1.
      rewrite ret_pc_even by (unfold PC_GUN_FETCH; lia).
      pose proof (pu_call_ret st st2 m1 m2 g g1 Hinv1 Hfr2 Henv2 Hgf2 Her1 Hm1 Hrok1) as Hinv2.
      destruct (pu_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
      pose proof Hgf2 as Hgf2'. destruct Hgf2' as [[_ Hrel2] _].
      destruct Hrel2 as (nx & ip & op & stt & sk & ni' & no' & ti' & to' & hw & eo & pa & rs & ao' & q0 & q1 & r1' & r2' &
                         Hh2 & _ & Hf2 & _).
      pose proof Hf2 as (_ & _ & _ & _ & _ & G6 & _). subst sk.
      pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hh2) as GK2.
      pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
      subst c0. rewrite (pa_gzw_wz r1). cbv beta. cbn [fst snd].
      destruct Hr as [Er|Er]; subst r1.
      * (* 0: round again *)
        replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
        eapply implM_evt.
        { eapply gun_fetch_more with (A := A) (lo := lo) (r := 0) (have := x_have (g_x g1)) (nxt := nx)
            (pos := x_pos (g_x g1)) (past := pa) (skip := g_skip g1) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip) (outp := op)
            (direct := g_direct g1) (jk := g_junk g1) (how := hw) (ag := g_again g1) (start := stt) (eof := eo)
            (level := g_level g1) (strategy := g_strategy g1) (reset := rs) (err := g_err g1) (msg := msg_addr addr g1)
            (pa := firstn 4 q0) (pd := firstn 4 (skipn 12 q0)) (pad1 := q1);
            first [exact FR2 | exact STK2 | exact GK2 | exact MI2 | lia]. }
        intros ms3 (y0 & y1 & y2 & y3 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y4 & y5 & y6 & y7 & m3 & -> & FR3 & STK3 & _ &
                    MU3 & WM3 & MI3).
        pose proof (pu_inv_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
        eapply IH; [exact Hinv3| exact (proj1 Hlr1 eq_refl)| lia| | | rewrite P1; exact Hp1| exact Hfc2].
        -- rewrite (same_pos_used g g1 Hpos1), Eu. exact Hused.
        -- split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)].
      * (* -1 with nothing out: -1 *)
        replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4, Eh0; reflexivity). cbv iota.
        pose proof GK2 as GK3. rewrite P4, Eh0 in GK3.
        eapply evt_mono.
        { eapply gun_fetch_fail with (A := A) (lo := lo) (nxt := nx) (pos := x_pos (g_x g1)) (past := pa)
            (skip := g_skip g1) (mode := g_mode g1) (fd := g_fd g1) (path := addr (fst (g_path g1)))
            (size := g_size g1) (want := g_want g1) (inp := ip) (outp := op) (direct := g_direct g1) (jk := g_junk g1)
            (how := hw) (ag := g_again g1) (start := stt) (eof := eo) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs) (err := g_err g1) (msg := msg_addr addr g1) (pa := firstn 4 q0)
            (pd := firstn 4 (skipn 12 q0)) (pad1 := q1);
            first [exact FR2 | exact STK2 | exact GK3 | exact MI2 | lia]. }
        intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 &
                    STK3 & _).
        unfold pu_K. rewrite un_k_err. apply pu_implM_gret. apply evt_done.
        apply (pu_exit_same st2 m2 m3 g1 w0 w1 w2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 FF2 fc2 Hinv2 MU3 WM3 MI3);
          [| split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]| exact Hfc2].
        rewrite (same_pos_used g g1 Hpos1), Eu. exact Hused.
    + (* the end of the input *)
      assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [contradiction| exact E]).
      apply us_skip_end; [exact Eh0| exact He| exact Eain|].
      pose proof Hzs as ZS0. rewrite Eain in ZS0.
      destruct (Z.eq_dec (g_how g) GZIP) as [Hgz|Hngz]; [destruct (Z.eq_dec (g_err g) Z_OK) as [Hok0|Hnok]|].
      * (* a gzip member, no error yet: gz_error(Z_BUF_ERROR, "unexpected end of file") *)
        replace ((g_how g =? GZIP) && (g_err g =? Z_OK)) with true by (rewrite Hgz, Hok0; reflexivity). cbv iota.
        eapply implM_evt.
        { eapply gun_L_eof_err with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g)
            (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
            (direct := g_direct g) (jk := g_junk g) (how := how) (ag := g_again g) (start := start) (eof := eof)
            (level := g_level g) (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
            (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
            first [exact FR | exact STK | exact GK0 | exact ZS0 | exact MI | (rewrite Ehw; exact Hgz) | exact Hok0 |
                   lia]. }
        intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & Ha &
                    FR1 & STK1 & _ & MU1 & WM1 & MI1).
        destruct Ha as (-> & -> & ->).
        pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
        eapply pu_eoferr; [exact Hinv1| exact Hs| exact Eh0| exact Hgz| exact He| | exact Hfrom| exact Hp1| exact Hfc].
        rewrite Eu. exact Hused.
      * replace ((g_how g =? GZIP) && (g_err g =? Z_OK)) with false
          by (rewrite Hgz; cbn [Z.eqb andb]; symmetry; apply Z.eqb_neq; exact Hnok).
        cbv iota. apply pu_implM_gret.
        eapply evt_mono.
        { eapply gun_L_eof_go with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g)
            (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
            (direct := g_direct g) (jk := g_junk g) (how := how) (ag := g_again g) (start := start) (eof := eof)
            (level := g_level g) (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
            (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
            first [exact FR | exact STK | exact GK0 | exact ZS0 | exact MI | (right; exact Hnok) | lia]. }
        intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 &
                    STK1 & _ & MU1 & WM1 & MI1).
        pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
        apply evt_done.
        eapply pu_past; [exact Hinv1| exact Hs| | exact Hfrom| exact Hp1| exact Hfc]. rewrite Eu. exact Hused.
      * replace ((g_how g =? GZIP) && (g_err g =? Z_OK)) with false
          by (rewrite (proj2 (Z.eqb_neq _ _) Hngz); reflexivity).
        cbv iota. apply pu_implM_gret.
        eapply evt_mono.
        { eapply gun_L_eof_go with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g)
            (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
            (direct := g_direct g) (jk := g_junk g) (how := how) (ag := g_again g) (start := start) (eof := eof)
            (level := g_level g) (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
            (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
            first [exact FR | exact STK | exact GK0 | exact ZS0 | exact MI | (left; rewrite Ehw; exact Hngz) | lia]. }
        intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 &
                    STK1 & _ & MU1 & WM1 & MI1).
        pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
        apply evt_done.
        eapply pu_past; [exact Hinv1| exact Hs| | exact Hfrom| exact Hp1| exact Hfc]. rewrite Eu. exact Hused.
  - (* skip as much as x.have holds *)
    apply us_skip_have; [exact Eh0|].
    rewrite pr_skip_have_eq.
    specialize (Hhv Eh0).
    (* nxt's range (gun_L_done / gun_L_more): nxt = out + next, inside the owned out buffer, below 2^63 *)
    assert (Hnx : 0 <= nxt < 2 ^ 63).
    { assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
      destruct (F2 Hol) as (po & Eout & Eoutp).
      pose proof (F3 Hol (fun _ => Eh0)) as Enxt.
      assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
      assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
      { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact Hs| exact Eout]. }
      pose proof Hrng as R. rewrite Forall_forall in R. pose proof (R _ Hpo) as Rpo. cbn [fst snd] in Rpo.
      rewrite Enxt, Eoutp. lia. }
    assert (Hzs' : forall m', munch [(A, A + GZ_OFF_STRM)] m m' -> wmono psegs m m' ->
              forall g' : G, s_ain (g_strm g') = s_ain (g_strm g) ->
              rw_cells psegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2)).
    { intros m' MU WM g' Ea. rewrite Ea. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
      change (Z.of_nat (cells_size (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2))) with 48.
      cbn [disjoint_from]. unfold GZ_OFF_STRM. split; [lia| exact I]. }
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* all of the skip: out of the loop *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      replace (g_skip (ps_upd g (g_skip g)) =? 0) with true
        by (symmetry; apply Z.eqb_eq; unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_skip]; lia).
      cbv iota.
      eapply evt_mono.
      { eapply gun_L_done with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
          (past := past) (skip := g_skip g) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
          (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
          (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0)
          (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
          first [exact FR | exact STK | exact GK | exact MI | lia]. }
      intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                  GH1 & MU1 & WM1 & MI1).
      set (g' := ps_upd g (g_skip g)).
      assert (GHm : rw_cells psegs m1 A
                      (gz_head (x_have (g_x g')) (nxt + g_skip g) (x_pos (g_x g')) (g_mode g') (g_fd g')
                               (addr (fst (g_path g'))) (g_size g') (g_want g') inp outp (g_direct g') how start eof past
                               (g_level g') (g_strategy g') rst 0 (g_seek g') (g_err g') (msg_addr addr g')
                               (pad0_14 g' pad0) pad1)).
      { apply (glk_hd_to g'); [exact Hm| exact L16|]. exact GH1. }
      pose proof (ps_upd_fields addr g (g_skip g) inp outp nxt start (g_skip g) ni no how eof past rst ao Hfields Hm
                    ltac:(lia)) as Hf'.
      rewrite Z.sub_diag in Hf'.
      assert (Hgf1 : gzh st m1 A (Some g')).
      { eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m1 g g' A nxt (nxt + g_skip g) inp outp start (g_skip g) 0 ni no no ti
                  to how eof past past rst ao ao pad0 pad1 p1 p2);
          first [exact Hfile | lazymatch goal with |- gz_ok _ => exact (ps_upd_ok g (g_skip g) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia)) end
                | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact (pu_munch_184 m m1 MU1)
                | exact WM1 | exact GHm | exact (Hzs' m1 MU1 WM1 g' eq_refl) | exact Hf' | exact Eain | reflexivity
                | lia]. }
      pose proof (pu_inv_head st m m1 g g' Hinv MU1 WM1 MI1 FR1 Hgf1 (ps_upd_er g (g_skip g) Her Hm ltac:(lia)) Hm
                    (pu_rd_same g g' st Hrok eq_refl eq_refl) (pu_own_ps g (g_skip g))) as Hinv1.
      eapply pu_kexit; [exact Hinv1| exact Hs| | | | exact Hfc].
      * rewrite (pu_used_ps g (g_skip g) Hgok ltac:(lia)), Eu. exact Hused.
      * split; [exact (proj1 Hfrom)| unfold g', ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos];
                                      pose proof (proj2 Hfrom); lia].
      * unfold g', ps_upd, POS_MAX. cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]. lia.
    + (* x.have's bytes, the loop again *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      replace (g_skip (ps_upd g (x_have (g_x g))) =? 0) with false
        by (symmetry; apply Z.eqb_neq; unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_skip]; lia).
      cbv iota.
      eapply implM_evt.
      { eapply gun_L_more with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
          (past := past) (skip := g_skip g) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
          (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
          (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0)
          (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
          first [exact FR | exact STK | exact GK | exact MI | lia]. }
      intros ms1 (y0 & y1 & y2 & y3 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y4 & y5 & y6 & y7 & m1 & -> & FR1 & STK1 & GH1 &
                  MU1 & WM1 & MI1).
      set (g' := ps_upd g (x_have (g_x g))).
      assert (GHm : rw_cells psegs m1 A
                      (gz_head (x_have (g_x g')) (nxt + x_have (g_x g)) (x_pos (g_x g')) (g_mode g') (g_fd g')
                               (addr (fst (g_path g'))) (g_size g') (g_want g') inp outp (g_direct g') how start eof past
                               (g_level g') (g_strategy g') rst (g_skip g - x_have (g_x g)) (g_seek g') (g_err g')
                               (msg_addr addr g') (pad0_14 g' pad0) pad1)).
      { apply (glk_hd_to g'); [exact Hm| exact L16|].
        unfold g', ps_upd. cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_have x_pos g_mode g_junk g_again].
        rewrite Z.sub_diag. exact GH1. }
      pose proof (ps_upd_fields addr g (x_have (g_x g)) inp outp nxt start (g_skip g) ni no how eof past rst ao Hfields Hm
                    ltac:(lia)) as Hf'.
      assert (Hgf1 : gzh st m1 A (Some g')).
      { eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m1 g g' A nxt (nxt + x_have (g_x g)) inp outp start (g_skip g)
                  (g_skip g - x_have (g_x g)) ni no no ti to how eof past past rst ao ao pad0 pad1 p1 p2);
          first [exact Hfile | lazymatch goal with |- gz_ok _ => exact (ps_upd_ok g (x_have (g_x g)) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia)) end
                | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng | exact (pu_munch_184 m m1 MU1)
                | exact WM1 | exact GHm | exact (Hzs' m1 MU1 WM1 g' eq_refl) | exact Hf' | exact Eain | reflexivity
                | lia]. }
      pose proof (pu_inv_head st m m1 g g' Hinv MU1 WM1 MI1 FR1 Hgf1 (ps_upd_er g (x_have (g_x g)) Her Hm ltac:(lia)) Hm
                    (pu_rd_same g g' st Hrok eq_refl eq_refl) (pu_own_ps g (x_have (g_x g)))) as Hinv1.
      eapply IH; [exact Hinv1| exact Hs| | | | | exact Hfc].
      * unfold g', ps_upd. cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_skip]. lia.
      * rewrite (pu_used_ps g (x_have (g_x g)) Hgok ltac:(lia)), Eu. exact Hused.
      * split; [exact (proj1 Hfrom)| unfold g', ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos];
                                      pose proof (proj2 Hfrom); lia].
      * unfold g', ps_upd, POS_MAX. cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip test, the entry test                                             *)
(* ------------------------------------------------------------------------- *)

Lemma pu_sk : forall (g : G) (st : St) (m : mem) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> g_size g <> 0 -> gz_used g <= gz_used g0 -> pu_from g -> - POS_MAX < x_pos (g_x g) -> frm0 fc ->
  implM psegs (un_j2 gops gfuel ch g) st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_SK) fc None m (seg_rom psegs)).
Proof.
  intros g st m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 F fc Hinv Hs Hused Hfrom Hp1 Hfc.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & _ & _ & F6 & _). subst skip.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK.
  unfold un_j2. apply pu_implM_gbind'.
  change (fun r s' ms' => implM psegs (un_k gops ch r) s' Q ms') with pu_K.
  destruct (Z.eq_dec (g_skip g) 0) as [Ek0|Ek].
  - unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb]. apply pu_implM_gret.
    pose proof GK as GK0. rewrite Ek0 in GK0.
    eapply evt_mono.
    { eapply gun_sk_none with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g)
        (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g) (how := how)
        (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst)
        (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact FR | exact STK | exact GK0 | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                _ & MU1 & WM1 & MI1).
    pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    exact (pu_kexit g st m1 u0 u1 u2 u3 b0 b1 b2 b3 b4 b5 b6 b7 x18 u4 u5 u6 u7 F fc Hinv1 Hs Hused Hfrom Hp1 Hfc).
  - unfold gz_skip_pending, gz_skip.
    replace (negb (g_skip g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    eapply implM_evt.
    { eapply gun_sk_loop with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (skip := g_skip g) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact FR | exact STK | exact GK | exact MI | lia]. }
    intros ms1 (y0 & y1 & y2 & y3 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y4 & y5 & y6 & y7 & m1 & -> & FR1 & STK1 & _ &
                MU1 & WM1 & MI1).
    pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply pu_loop; [exact Hinv1| exact Hs| lia| exact Hused| exact Hfrom| exact Hp1| exact Hfc].
Qed.

(** From 1.4's entry test ([GUN_J1], gz_look's return) on. *)
Lemma pu_j1 : forall (g : G) (st : St) (m : mem) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pu_inv st m g -> same_pos g0 g -> ((g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> g_size g <> 0) ->
  - POS_MAX < x_pos (g_x g0) -> frm0 fc ->
  implM psegs (un_j1 gops gfuel ch g) st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz ch) (wz A) a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GUN_J1) fc None m (seg_rom psegs)).
Proof.
  intros g st m x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 F fc Hinv Hsp0 Hsz Hp0 Hfc. laws.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok).
  destruct (pu_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold in_int in Ok18, Ok26, Hch. unfold POS_MAX in *.
  pose proof (ER_AG g Her Hm) as Hag0.
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK.
  pose proof Hsp0 as (P1 & P2 & P3 & P4 & P5).
  assert (Eused : gz_used g = gz_used g0) by exact (same_pos_used g0 g Hsp0).
  assert (Hfrom : pu_from g) by (split; [exact P5| lia]).
  unfold un_j1. destruct (un_refused g) eqn:Er.
  - (* a serious error, no stall, no output buffer: -1 *)
    apply pu_implM_gret.
    unfold un_refused in Er. apply andb_true_iff in Er. destruct Er as [Er Esz]. apply andb_true_iff in Er.
    destruct Er as [Eer Eag]. apply negb_true_iff, orb_false_iff in Eer. destruct Eer as [E1 E2].
    apply Z.eqb_neq in E1, E2. apply Z.eqb_eq in Eag, Esz.
    eapply evt_mono.
    { eapply gun_j1_refused with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact FR | exact STK | exact GK | exact MI | exact E1 | exact E2 | exact Eag | exact Esz | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    exact (pu_exit_same st m m' g w0 w1 w2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F fc Hinv MU WM MI' ltac:(lia) Hfrom Hfc).
  - (* on: no stall, so the clear is [ret]; then the skip test *)
    assert (Hs : g_size g <> 0).
    { intros E0. unfold un_refused in Er. rewrite Hag0, E0 in Er. cbn [Z.eqb] in Er. rewrite !andb_true_r in Er.
      apply negb_false_iff, orb_true_iff in Er.
      apply Hsz; [destruct Er as [Er|Er]; apply Z.eqb_eq in Er; [left| right]; exact Er| exact E0]. }
    rewrite (un_unstall0 gops g Hag0). apply pu_implM_gbind'. apply pu_implM_gret. apply evt_done. cbv beta.
    eapply implM_evt.
    { eapply gun_j1_go with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact FR | exact STK | exact GK | exact MI | (right; right; right; exact Hs) | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                GH1 & MU1 & WM1 & MI1).
    pose proof (pu_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply implM_evt.
    { eapply gun_j2_noag with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
        (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g)
        (how := how) (ag := g_again g) (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (err := g_err g) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact FR1 | exact STK1 | exact GH1 | exact MI1 | exact Hag0 | lia]. }
    intros ms2 (y0 & y1 & y2 & y3 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y4 & y5 & y6 & y7 & m2 & -> & FR2 & STK2 &
                _ & MU2 & WM2 & MI2).
    pose proof (pu_inv_same st m1 m2 g Hinv1 MU2 WM2 MI2 FR2) as Hinv2.
    eapply pu_sk; [exact Hinv2| exact Hs| lia| exact Hfrom| unfold POS_MAX; lia| exact Hfc].
Qed.

(** At the entry, the frame pushed: the invariant. *)
Lemma pu_entry_inv : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono psegs mE m1 -> mem_inv psegs m1 ->
  gun_frame m1 sp ra s0 s1 s2 -> gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE ->
  pu_inv sE m1 g0.
Proof.
  intros m1 MU WM MI1 FR1 Hgf Hsrc Her Hrok. laws.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  refine (conj _ (conj (Lloc c sE mE m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) (conj FR1 (conj _ (conj Her (conj Hm0 Hrok)))))).
  - exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pu_sp'; lia) MU' WM MI1).
  - eapply pu_gzf_away; [exact Hgf| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** A read handle, from gzungetc's entry: gz_look when fresh, then the entry test. *)
Lemma pu_main : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> - POS_MAX < x_pos (g_x g0) ->
  frm0 fc ->
  implM psegs (gbind gops (if (g_how g0 =? LOOK) && (x_have (g_x g0) =? 0)
                           then gbind gops (gz_look gops gfuel g0) (fun x => match x with (g', _) => gret gops g' end)
                           else gret gops g0) (un_j1 gops gfuel ch)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ch) (wz A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_UNGETC) fc None mE (seg_rom psegs)).
Proof.
  intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgf Hsrc Her Hrok Hp1 Hfc. laws.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgf as Hf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [Hnz Hhi]].
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold in_int in Ok9.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g0 eq_refl Hm0) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F4 Hm0) as (Est & Ehw & Eef & Epa).
  pose proof (glk_hd_of g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm0 Hhead) as GK.
  destruct (Z.eq_dec (x_have (g_x g0)) 0) as [Eh0|Eh0]; [destruct (Z.eq_dec (g_how g0) LOOK) as [Elk|Elk]|].
  - (* a fresh read handle: gz_look first, which returns to the entry test *)
    replace ((g_how g0 =? LOOK) && (x_have (g_x g0) =? 0)) with true by (rewrite Elk, Eh0; reflexivity).
    apply pu_implM_gbind'. apply pu_implM_gbind'.
    pose proof GK as GK0. rewrite Eh0 in GK0.
    eapply implM_evt.
    { eapply gun_to_look with (A := A) (lo := lo) (mode := g_mode g0) (fd := g_fd g0) (path := addr (fst (g_path g0)))
        (size := g_size g0) (want := g_want g0) (inp := inp) (outp := outp) (direct := g_direct g0) (jk := g_junk g0)
        (how := how) (ag := g_again g0) (start := start) (eof := eof) (level := g_level g0) (strategy := g_strategy g0)
        (reset := rst) (err := g_err g0) (msg := msg_addr addr g0) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact STK | exact GK0 | exact MI | exact Hm0 | (rewrite Ehw; exact Elk) | lia]. }
    intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & Ha0 &
                FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    subst b0.
    pose proof (pu_entry_inv m1 MU1 WM1 MI1 FR1 Hf0 Hsrc Her Hrok) as Hinv1.
    pose proof Hinv1 as (Henv1 & _ & _ & Hgf1 & _).
    pose proof (LOOKC g0 A Eh0) as LK. unfold gz_contract, call_contract in LK.
    eapply implM_mono.
    { change (wz GZ_LOOK) with (wz (gzio_pc FGz_look)).
      eapply LK; [exact Henv1| | rewrite pu_sp'; lia| exact pu_sp_mod| exact Hfc].
      cbv beta. unfold rd_live. exact (conj (conj Hgf1 eq_refl) (conj Hm0 (conj Her Hrok))). }
    intros [ga ra'] s' ms' Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as [(Ec0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]].
    cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Hlra.
    cbv beta iota. apply pu_implM_gret. apply evt_done. cbv beta.
    rewrite ret_pc_even by (unfold GUN_J1; lia).
    pose proof (pu_call_ret sE s' m1 m2 g0 ga Hinv1 Hfr2 Henv2 Hgfa Hera Hmga Hroka) as Hinv2.
    eapply pu_j1; [exact Hinv2| exact Hposa| | exact Hp1| exact Hfc2].
    intros Herr0. destruct Hr as [E|E]; [exact (proj1 Hlra E)|].
    destruct (proj2 Hlra E) as [N1 N2]. destruct Herr0; contradiction.
  - (* not fresh (how not LOOK): straight to the entry test *)
    replace ((g_how g0 =? LOOK) && (x_have (g_x g0) =? 0)) with false
      by (rewrite (proj2 (Z.eqb_neq _ _) Elk); reflexivity).
    apply pu_implM_gbind'. apply pu_implM_gret.
    eapply evt_mono.
    { eapply gun_entry_j1 with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (pos := x_pos (g_x g0))
        (past := past) (skip := skip) (mode := g_mode g0) (fd := g_fd g0) (path := addr (fst (g_path g0)))
        (size := g_size g0) (want := g_want g0) (inp := inp) (outp := outp) (direct := g_direct g0) (jk := g_junk g0)
        (how := how) (ag := g_again g0) (start := start) (eof := eof) (level := g_level g0) (strategy := g_strategy g0)
        (reset := rst) (err := g_err g0) (msg := msg_addr addr g0) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact STK | exact GK | exact MI | exact Hm0 | (left; rewrite Ehw; exact Elk) | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                GH1 & MU1 & WM1 & MI1).
    pose proof (pu_entry_inv m1 MU1 WM1 MI1 FR1 Hf0 Hsrc Her Hrok) as Hinv1.
    eapply pu_j1; [exact Hinv1| exact (same_pos_refl g0)| | exact Hp1| exact Hfc].
    intros _. destruct Ehow as [E|(_ & _ & S)]; [contradiction| exact S].
  - (* not fresh (x.have <> 0): straight to the entry test *)
    replace ((g_how g0 =? LOOK) && (x_have (g_x g0) =? 0)) with false
      by (rewrite (proj2 (Z.eqb_neq _ _) Eh0), andb_false_r; reflexivity).
    apply pu_implM_gbind'. apply pu_implM_gret.
    eapply evt_mono.
    { eapply gun_entry_j1 with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (pos := x_pos (g_x g0))
        (past := past) (skip := skip) (mode := g_mode g0) (fd := g_fd g0) (path := addr (fst (g_path g0)))
        (size := g_size g0) (want := g_want g0) (inp := inp) (outp := outp) (direct := g_direct g0) (jk := g_junk g0)
        (how := how) (ag := g_again g0) (start := start) (eof := eof) (level := g_level g0) (strategy := g_strategy g0)
        (reset := rst) (err := g_err g0) (msg := msg_addr addr g0) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact STK | exact GK | exact MI | exact Hm0 | (right; exact Eh0) | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 &
                GH1 & MU1 & WM1 & MI1).
    pose proof (pu_entry_inv m1 MU1 WM1 MI1 FR1 Hf0 Hsrc Her Hrok) as Hinv1.
    eapply pu_j1; [exact Hinv1| exact (same_pos_refl g0)| | exact Hp1| exact Hfc].
    intros _. specialize (Hhv Eh0). clear - Hhv Eh0 Ok1 Ok2. lia.
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gzungetc                                                                  *)
(* ------------------------------------------------------------------------- *)

(** [GzReadContracts.gzungetc_stmt]. *)
Theorem gzungetc_ok :
  gzungetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof.
  unfold gzungetc_stmt. intros f file ch Hc Hapi Hroom Hpos1. unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Ha0 & [Hf Ha1] & Hrok). subst a0 a1. rewrite (pa_gzw_wz ch). laws.
  change (wz (gzio_pc FGzungetc)) with (wz GZ_UNGETC).
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  unfold in_int in Hc.
  destruct f as [g|].
  2: { (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    unfold gzungetc. apply pu_implM_gret.
    eapply evt_mono; [eapply gun_null with (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own None)) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|intros g' E; discriminate E].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact I]|].
    split; [lia|]. split; [exact (gz_step_same None 0 ltac:(lia))|]. intros g' E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  unfold in_int in Ok4, Ok9.
  pose proof (Hroom g eq_refl) as HU. rewrite Z.add_0_r in HU. fold (gz_used g) in HU.
  pose proof (Hpos1 g eq_refl) as Hp1.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
  2: { (* not a read handle: -1 *)
    rewrite (un_notread gops gfuel ch g Hm). apply pu_implM_gret.
    destruct (glk_hd_any g Hhead) as [jk GK].
    eapply evt_mono.
    { eapply gun_notread with (A := addr (g_self g)) (lo := lo) (have := x_have (g_x g)) (nxt := nxt)
        (pos := x_pos (g_x g)) (past := past) (skip := skip) (mode := g_mode g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (jk := jk) (how := how) (ag := g_again g) (start := start) (eof := eof)
        (level := g_level g) (strategy := g_strategy g) (reset := rst) (err := g_err g) (msg := msg_addr addr g)
        (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact STK | exact GK | exact MI | exact Hm | lia]. }
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hrok].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
    { eapply pu_gzf_away; [exact Hf0| exact Hsrc| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
    split; [lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi]. }
  rewrite (un_unfold gops gfuel ch g Hm).
  eapply (pu_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) ch);
    first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact HU | exact Hm |
           exact Hf0 | exact Hsrc | exact Her | exact Hrok | exact Hp1 | exact Hfc | (unfold in_int; lia) | lia].
Qed.

End Ungetc.
