(* SPDX-License-Identifier: MIT *)
(** * GzU.UPRead — U4: gz_read's contracts on gzio's UBSan image ([usegs]), the read handle's paths, from
    GzR.PRead

    [GzReadContracts.gz_read_stmt] and [gz_read0_stmt] at [usegs], from [URRead]'s segments, memcpy's machine contract at
    the UBSan link ([UF_memcpy.memcpy_spec_u]), gz_fetch's contract ([gz_fetch_stmt] at [usegs], GzU/UPFetch) and
    gz_skip's ([UReadStmts.gz_skip_stmt_u], GzU/UPSkip; for gz_read0 the stronger [UPSkipH.gz_skip_have0_stmt_u]: a
    skip from [x.have = 0] leaves it 0).  On UBSan gz_skip is a call; the copy loop is GzR/PRead's.  The loop invariant
    [ur_inv] keeps [env] at gz_read's entry sp (its frame's [n] cell at sp + 12 is written in every round); each call
    pushes to the frame's sp ([ur_call_env]) and pops back ([ur_call_ret]).  Section hypotheses as GzR/PRead's, with
    gz_skip's stack budget [skip_stack] and [law_owned_align]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame PRead PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGiPcs UPAvailKit UReadKit UPReadKit URRead
  UReadStmts UF_memcpy UPSkipH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzRU Require UngErr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require UPSkip UPDecomp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* Byte ranges at [usegs]                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma ur_bytes_sub : forall (m : mem) a (l : list byte) off k,
  bytes_at usegs m a l -> 0 <= off -> 0 <= k -> off + k <= Z.of_nat (length l) ->
  bytes_at usegs m (a + off) (firstn (Z.to_nat k) (skipn (Z.to_nat off) l)).
Proof.
  intros m a l off k H Ho Hk Hl.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Z.of_nat (Nat.min (Z.to_nat off) (length l))) with off in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat off) l)) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma ur_wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 -> wr_at usegs m a n1 -> wr_at usegs m (a + n1) n2 ->
  wr_at usegs m a (n1 + n2).
Proof.
  intros m a n1 n2 H1 H2 (Ha & Hb & Hc) (Ha' & Hb' & Hc'). split; [lia|]. split; [lia|].
  intros i Hi. destruct (Z_lt_le_dec i n1) as [L|L]; [apply Hc; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply Hc'. lia.
Qed.

Lemma ur_u8arr_app : forall (m : mem) a (l1 l2 : list byte), u8arr usegs m a l1 ->
  u8arr usegs m (a + Z.of_nat (length l1)) l2 -> u8arr usegs m a (l1 ++ l2).
Proof.
  intros m a l1 l2 [B1 W1] [B2 W2]. split.
  - apply bytes_at_app. split; assumption.
  - rewrite length_app, Nat2Z.inj_add. apply ur_wr_at_app; [lia| lia| exact W1| exact W2].
Qed.

Lemma ur_u8arr_nil : forall (m : mem) a, 0 <= a <= 2 ^ 64 -> u8arr usegs m a [].
Proof.
  intros m a H. split; [apply bytes_at_nil; exact H|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Section ReadU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable skip_stack : Z.
Hypothesis Hs96 : 96 <= stack_of FGz_read.
Hypothesis Hsf : 80 + stack_of FGz_fetch <= stack_of FGz_read.
Hypothesis Hss : 80 + skip_stack <= stack_of FGz_read.
Hypothesis Hse : 80 + stack_of FGz_error <= stack_of FGz_read.
Hypothesis Hsd : 80 + stack_of FGz_decomp <= stack_of FGz_read.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
(** A call keeps the caller's own memory ([GzEnvLaws.client_laws]). *)
Hypothesis CLAWS : client_laws env frame client.
Hypothesis FETCHC :
  gz_fetch_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Hypothesis SKIPC :
  gz_skip_stmt_u gops gfuel skip_stack addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis ERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis DECOMP :
  gz_decomp_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.

Lemma client_frame_u : forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.
Proof using CLAWS env ptr. exact (proj1 CLAWS). Qed.

Lemma client_keep_u : forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.
Proof using CLAWS env ptr. exact (proj1 (proj2 CLAWS)). Qed.

Lemma client_stack_u : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof using CLAWS frame. exact (proj2 (proj2 CLAWS)). Qed.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma ur_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma ur_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma ur_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM usegs (gunr gops (A:=A)) s Q ms.
Proof using gunr_munr. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Lemma ur_implM_of_evt : forall {A} (x : @M St A) s Q ms, evt usegs (fun ms' => implM usegs x s Q ms') ms ->
  implM usegs x s Q ms.
Proof using. intros A x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** The copy loop's arms. *)
Lemma ur_read_have : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) <> 0 ->
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then evt usegs (Q (pr_upd g (Z.min len (x_have (g_x g))),
                      acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                      len - Z.min len (x_have (g_x g))) s) ms
   else implM usegs (gz_read_loop gops gfuel n (pr_upd g (Z.min len (x_have (g_x g))))
                       (len - Z.min len (x_have (g_x g)))
                       (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))) s Q ms) ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof using gbind_mbind gret_mret.
  intros n g len acc s Q ms Hl Hh H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv beta iota zeta. unfold pr_upd in H. cbn [g_err set_pos set_have set_xnext set_x].
  revert H. destruct ((len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)); intros H;
    [apply ur_implM_gret; exact H| exact H].
Qed.

Lemma ur_read_end : forall n (g : G) len acc s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt usegs (Q (g', acc, len) s') ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof using gbind_mbind gret_mret.
  intros n g len acc s Q ms Hh He Ha H. cbn [gz_read_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply ur_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'. apply ur_implM_gret. exact H'.
Qed.

Lemma ur_read_fetch : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  (g_how g = LOOK \/ len < g_size g * 2) ->
  implM usegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt usegs (Q (fst r, acc, len) s') ms'
                     else implM usegs (gz_read_loop gops gfuel n (fst r) len acc) s' Q ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof using gbind_mbind gret_mret.
  intros n g len acc s Q ms Hl Hh He Hw H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He. cbn [negb andb orb Z.eqb].
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with true
    by (destruct Hw as [E|E]; [rewrite E; reflexivity| symmetry; apply orb_true_iff; right; apply Z.ltb_lt; exact E]).
  cbv beta iota.
  apply ur_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply ur_implM_gret; exact H'| exact H'].
Qed.

Lemma ur_read_gzip : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 -> g_eof g = 0 ->
  g_how g <> LOOK -> g_how g <> COPY -> g_size g * 2 <= len ->
  implM usegs (gz_decomp gops gfuel (set_aout len g) true) s
    (fun r s' ms' =>
       if (len - x_have (g_x (fst (fst r))) =? 0) || (snd r =? -1)
       then evt usegs (Q (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r))))
                            (set_have 0 (fst (fst r))), acc ++ snd (fst r), len - x_have (g_x (fst (fst r)))) s') ms'
       else implM usegs (gz_read_loop gops gfuel n
                           (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))))
                           (len - x_have (g_x (fst (fst r)))) (acc ++ snd (fst r))) s' Q ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof using gbind_mbind gret_mret.
  intros n g len acc s Q ms Hl Hh He Hw Hc Hs H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh, He. cbn [negb andb orb Z.eqb].
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; exact Hw| apply Z.ltb_ge; lia]).
  replace (g_how g =? COPY) with false by (symmetry; apply Z.eqb_neq; exact Hc).
  cbv beta iota.
  apply ur_implM_gbind'. eapply implM_mono; [exact H|]. intros [[g1 got] r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota zeta.
  destruct ((len - x_have (g_x g1) =? 0) || (r1 =? -1)); [apply ur_implM_gret; exact H'| exact H'].
Qed.


Lemma ur_model_read : forall (g : G) len s Q ms, len <> 0 ->
  implM usegs (gz_skip_pending gops gfuel g) s
    (fun r s' ms' => if snd r =? -1 then evt usegs (Q (fst r, []) s') ms'
                     else implM usegs (gz_read_loop gops gfuel gfuel (fst r) len []) s'
                            (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'') ms') ms ->
  implM usegs (gz_read gops gfuel g len) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g len s Q ms Hl H. unfold gz_read.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl). cbv iota.
  apply ur_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct (r1 =? -1); [apply ur_implM_gret; exact H'|].
  apply ur_implM_gbind'. eapply implM_mono; [exact H'|]. intros [[g2 got] lft] s'' ms'' H''.
  cbv beta iota. apply ur_implM_gret. exact H''.
Qed.

(* ------------------------------------------------------------------------- *)

Lemma ur_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof using.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma ur_zlen_app : forall (l1 l2 : list Z), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof using. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma ur_lsub_len : forall (l : list Z) off k, 0 <= off -> 0 <= k -> off + k <= zlen l -> zlen (lsub l off k) = k.
Proof using. intros l off k H1 H2 H3. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. Qed.

Lemma ur_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof using. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read's paths                                                           *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_read.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HAal : A mod 16 = 0.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.
Hypothesis HBfs : Bf + len0 <= lo \/ bv_unsigned sp <= Bf.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : G * list Z => own (Some (fst r)))
                       (fun r s' m' a0' => a0' = wz (zlen (snd r))
                          /\ rd_after usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A
                               (Some (fst r)) s' m'
                          /\ bytes_at usegs m' Bf (gz_bytes (snd r))
                          /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 + len0 /\ zlen (snd r) <= len0
                          /\ rd_arr usegs m' Bf len0 /\ g_fd (fst r) = g_fd g0
                          /\ x_pos (g_x g0) <= x_pos (g_x (fst r)))).
Hypothesis HB : gz_used g0 + len0 <= POS_MAX.

Lemma ur_sp' : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp - 80.
Proof using HA0 Hsp63 Hlo0 HlenE A lo Hs96 stack_of. rewrite unsigned_lit; lia. Qed.

Lemma ur_sp_mod : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0.
Proof using HA0 Hsp63 Hlo0 HspE HlenE A lo Hs96 stack_of.
  rewrite ur_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 80) 5 16) by lia.
  replace (bv_unsigned sp - 80 + 5 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At gz_read's loop and calls: what the gz layer owns at gz_read's entry sp, the client framed since the entry,
    the frame, the handle, the caller's buffer its own. *)
Definition ur_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) sp tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ client c st sp Bf len0.

Lemma ur_stk : forall st m g, ur_inv st m g -> stk usegs m lo (bv_unsigned sp + -80) /\ mem_inv usegs m.
Proof using HA0 Hlo0 HlenE LAWS Hs96 stack_of.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S.
    destruct (stk_split usegs m lo (bv_unsigned sp + -80) (bv_unsigned sp) S ltac:(lia)) as [S1 _]. exact S1.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

(** [env] at the frame's sp, for a call. *)
Lemma ur_call_env : forall st m g, ur_inv st m g -> env c st m (own (Some g)) (wz (bv_unsigned sp + -80)) tp lo.
Proof using HA0 Hsp63 Hlo0 HlenE LAWS Hs96 stack_of.
  intros st m g Hinv. destruct (ur_stk st m g Hinv) as [_ MI]. destruct Hinv as (Henv & _). laws.
  eapply Lpush; [exact Henv| rewrite ur_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
Qed.

(** What the handle owns misses the caller's buffer. *)
Lemma ur_sep : forall st m g, ur_inv st m g ->
  Forall (fun iv => Bf + len0 <= fst iv \/ snd iv <= Bf) (gz_fp addr dblocks iblocks g).
Proof using LAWS.
  intros st m g (Henv & _ & _ & _ & _ & _ & _ & Hcl). laws. exact (Lcsep _ _ _ _ _ _ _ _ _ Henv Hcl).
Qed.

Lemma ur_sepA : forall st m g, ur_inv st m g -> Bf + len0 <= A \/ A + GZ_STATE_SIZE <= Bf.
Proof using LAWS.
  intros st m g Hinv. pose proof (ur_sep st m g Hinv) as Hsep. destruct Hinv as (_ & _ & _ & [[Hfile _] _] & _).
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
  rewrite <- Hfile in D. exact D.
Qed.

(** Writes in the head and in gz_read's frame are local. *)
Lemma ur_munch_own : forall m m' g, A = addr (g_self g) ->
  munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' ->
  munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m'.
Proof using HA0 Hlo0 HspE HlenE Hs96 stack_of.
  intros m m' g Hfile MU. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [H1 [H2 _]]. rewrite <- Hfile in H2.
  unfold GZ_STATE_SIZE in H2. split; [lia| split; [lia| exact I]].
Qed.

(** A local write between calls: the invariant for the new handle. *)
Lemma ur_local : forall st m m' g g', ur_inv st m g ->
  munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> ur_inv st m' g'.
Proof using HA0 Hlo0 HspE HlenE LAWS Hs96 stack_of.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Henv (ur_munch_own m m' g Hfile MU) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))).
Qed.

(** A call (at the frame's sp) returned: the invariant for its handle, the caller's buffer untouched. *)
Lemma ur_call_ret : forall st st' m m' g g',
  ur_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -80)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -80)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  ur_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof using HA0 Hsp63 Hlo0 HlenE HenvE g0 CLAWS LAWS Hs96 stack_of.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -80)) [] [] Hfr' ltac:(rewrite ur_sp'; lia) (fun x H => H))
    as Fr0.
  assert (FR' : rw_cells usegs m' (bv_unsigned sp + -80)
                  [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite ur_sp'; lia| exact I]. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv') as STK'. rewrite ur_sp' in STK'.
  replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in STK' by lia.
  pose proof (pf_frame_stk m' lo (bv_unsigned sp) 80 _ STK' FR' eq_refl ltac:(lia)) as STKt.
  pose proof (Lpop c st' m' _ sp (wz (bv_unsigned sp + -80)) tp lo sE mE _ Henv' HenvE ltac:(rewrite ur_sp'; lia)
                ltac:(rewrite ur_sp'; exact STKt)) as Henv2.
  split; [|intros x Hx; exact (client_keep_u c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv2 (conj _ (conj (ex_intro _ j FR') (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -80)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite ur_sp'; lia) (fun x _ => I))).
  - exact (client_frame_u c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** gz_read's return (after local writes or none): the contract's post. *)
Lemma ur_exit : forall st m m' g g' got (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ur_inv st m g -> munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> rd_ok rd_eof (Some g') st -> own (Some g') = own (Some g) ->
  bytes_at usegs m' Bf (gz_bytes got) -> g_mode g' = GZ_READ -> gz_used g' <= gz_used g0 + len0 ->
  zlen got <= len0 -> rd_arr usegs m' Bf len0 -> g_fd g' = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g') -> frm0 fc ->
  Q (g', got) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zlen got)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using HA0 Hlo0 HspE HlenE LAWS Hs96 stack_of.
  intros st m m' g g' got t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hb Hm' Hused
    Hgl Hall Hfd' Hp' Hfc.
  destruct Hinv as (Henv & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Henv (ur_munch_own m m' g Hfile MU) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [reflexivity|].
  split; [|split; [exact Hb| split; [exact Hm'| split; [exact Hused| split; [exact Hgl| split; [exact Hall|
          split; [exact Hfd'| exact Hp']]]]]]].
  unfold rd_after. exact (conj Hgf' (conj Her' Hrok')).
Qed.

(** Bytes in [out]: [n] stored, then memcpy copies [k = min(len, have)] of them to the caller's buffer. *)
Lemma ur_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ur_inv st m g -> x_have (g_x g) <> 0 -> zlen acc < len0 ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr usegs m (Bf + zlen acc) rest ->
  (forall (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     ur_inv st m1 g ->
     grd_frame_n m1 sp ra s0 s1 s2 s3 s4 s5 s6 (Z.min (len0 - zlen acc) (x_have (g_x g))) ->
     u8arr usegs m1 Bf
       (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (len0 - zlen acc) (x_have (g_x g))))) ->
     u8arr usegs m1 (Bf + zlen acc + Z.min (len0 - zlen acc) (x_have (g_x g)))
       (skipn (Z.to_nat (Z.min (len0 - zlen acc) (x_have (g_x g)))) rest) ->
     P (MS (mkR (wz PC_GRD_MCPY) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc))
                (wz (Bf + zlen acc)) a1 a2 a3 a4 a5 a6 a7 (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1))
                (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (wz PC_GRD_MCPY) fc None m1 (seg_rom usegs))) ->
  evt usegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (len0 - zlen acc)) (wz (Bf + zlen acc)) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof using HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE zri_frame zrd_frame law_below LAWS Hs96 stack_of.
  intros P g st m acc rest ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv Hh Hacc Hb Hrl Hu K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (ur_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (ur_stk st m g Hinv) as [STK MI].
  pose proof (ur_sep st m g Hinv) as Hsep.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  specialize (Hhv Hh).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _).
  pose proof (Hmout Hol) as Hob.
  pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { change (In (addr po, addr po + zlen (b_data (g_out g)))
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
    right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  rewrite Forall_forall in Hsep, Hrng, Hbelow.
  pose proof (Hsep _ Hpo) as Dpo. pose proof (Hrng _ Hpo) as Rpo. pose proof (Hbelow _ Hpo) as Bpo.
  cbn [fst snd] in Dpo, Rpo, Bpo.
  set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
  assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
  destruct (pr_u8arr_split m (Bf + zlen acc) rest k Hu ltac:(lia)) as [Hdst Hrest].
  assert (Hsrc : bytes_at usegs m nxt (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))).
  { rewrite Enxt. unfold lsub, gz_bytes. rewrite <- firstn_map, <- skipn_map.
    apply ur_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Hlo_out. lia. }
  assert (Hsl : length (gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k)) = Z.to_nat k).
  { unfold gz_bytes, lsub. rewrite length_map, length_firstn, length_skipn. unfold zlen in Hlo_out. lia. }
  (* n stored, then memcpy(buf, next, k) *)
  eapply evt_cut.
  { eapply grm_to_memcpy with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (got := zlen acc)
      (len := len0 - zlen acc) (buf := Bf + zlen acc);
      first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & [jn FRn] & STK1 & GH1 & MU1 & WM1 &
              MI1).
  fold k in FRn.
  (* the frame write misses the buffer and what the handle owns *)
  assert (Dfr : forall a n, (a + n <= lo \/ bv_unsigned sp <= a) ->
            disjoint_from [(bv_unsigned sp - 80, bv_unsigned sp)] a n).
  { intros a n Ha. cbn [disjoint_from]. split; [lia| exact I]. }
  unfold GI_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec_u with (src := gz_bytes (lsub (b_data (g_out g)) (x_next (g_x g)) k))
      (junk := firstn (Z.to_nat k) rest).
    - rewrite unsigned_lit by lia. eapply bytes_at_transport; [exact Hsrc| exact MU1|].
      rewrite Hsl. apply Dfr. left. lia.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. eapply rw_cells_transport; [exact Hdst| exact MU1| exact WM1|].
      cbn [cells_size csize Nat.add]. apply Dfr. lia.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI1. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & -> & MU2 & WM2 & MI2 & Hc2 & _).
  rewrite ret_pc_even by (unfold PC_GRD_MCPY; lia).
  rewrite !unsigned_lit in MU2, Hc2 by lia.
  laws.
  (* env: the frame write is local, the copy is the client's *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lown c st m m1 _ sp tp lo Henv MU1' WM1 MI1) as [Henv1 Hfr1].
  assert (MU2' : munch [(Bf, Bf + len0)] m1 m2).
  { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m1 m2 _ sp tp lo Bf len0 Henv1 Hcl MU2' WM2 MI2) as [Henv2 Hfr2].
  assert (FRn2 : rw_cells usegs m2 (bv_unsigned sp + -80)
                   [CB 12 jn; C4 (wz k); C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FRn| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
    split; [lia| exact I]. }
  apply evt_done. apply K.
  - refine (conj Henv2 (conj _ (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr
               (Ltrans _ _ _ _ _ _ _ _ _ (Lmono c st st m m1 sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))
                  Hfr2)).
    + unfold grd_frame. eapply grd_merge16; [| exact FRn2]; reflexivity.
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| | exact Eain| exact MU2| exact WM2|].
      * eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1|].
        apply Forall_forall. intros [x y] Hxy. pose proof (Hbelow _ Hxy) as D. cbn [fst snd] in D |- *.
        cbn [disjoint_from]. split; [lia| exact I].
      * apply Forall_forall. intros [x y] Hxy. pose proof (Hsep _ Hxy) as D. cbn [fst snd] in D |- *.
        cbn [disjoint_from]. split; [lia| exact I].
  - exists jn. exact FRn2.
  - unfold gz_bytes. rewrite map_app. apply ur_u8arr_app.
    + eapply u8arr_transport; [eapply u8arr_transport; [exact Hb| exact MU1| exact WM1|]| exact MU2| exact WM2|].
      * unfold gz_bytes. rewrite length_map. apply Dfr. unfold zlen in *. lia.
      * cbn [disjoint_from]. split; [|exact I]. unfold gz_bytes. rewrite length_map. unfold zlen in *. lia.
    + rewrite length_map. exact (u8arr_of_rw_cells usegs m2 _ _ _ Hc2).
  - eapply u8arr_transport; [eapply u8arr_transport; [exact Hrest| exact MU1| exact WM1|]| exact MU2| exact WM2|].
    + rewrite length_skipn. apply Dfr. lia.
    + cbn [disjoint_from]. split; [lia| exact I].
Qed.

Lemma ur_exit_at : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  ur_inv st m g -> lft = len0 - zlen acc -> 0 <= lft ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = lft -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + lft <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  evt usegs (Q (pr_fin (g, acc, lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz lft) (wz (Bf + zlen acc)) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof using HB HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE CLAWS zri_frame zrd_frame law_below LAWS Hs96 stack_of.
  intros g st m acc rest lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 F fc
    Hinv Elft Hl0 Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (ur_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (ur_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & _ & Eef & _). subst eof.
  assert (Hrd : rd_arr usegs m Bf len0 -> True) by (intros; exact I).
  unfold pr_fin. cbn [fst snd].
  destruct (Z.eq_dec lft 0) as [L0|L0]; [|destruct (Z.eq_dec (g_eof g) 0) as [E0|E0]].
  - (* nothing left: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite L0; reflexivity). cbv iota.
    eapply evt_mono.
    { eapply grd_exit_noeof with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia | (left; lia) | (right; lia) | idtac "LEFTGOAL"; match goal with |- ?T => idtac T end; fail]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (ur_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (ur_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU2| exact WM2|
                           apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply ur_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* not at the end: no past *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false by (rewrite E0; destruct (lft =? 0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grd_exit_noeof with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia | (left; lia) | (right; lia) | idtac "LEFTGOAL"; match goal with |- ?T => idtac T end; fail]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m2) by (eapply munch_weaken; [|exact MU2]; intros x _; exact I).
    eapply (ur_exit st m m2 g g acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| | exact Her| exact Hrok| reflexivity|
                                       | exact Hm| rewrite (ur_used0 g Hseek); lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU2| exact WM2|
                           apply Forall_forall; intros iv _; exact I].
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2| exact I].
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply ur_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2| exact I].
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2| exact I].
  - (* bytes wanted at the end: past = 1 *)
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grd_exit_eof with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia | (left; lia) | (right; lia) | idtac "LEFTGOAL"; match goal with |- ?T => idtac T end; fail]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    assert (MU2'' : munch [(A, A + 184)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    eapply (ur_exit st m m2 g (set_past 1 g) acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                   exact (pr_past_er g Her)|
                                                   exact (ur_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                   | exact Hm| rewrite (ur_used0 (set_past 1 g) Hseek);
                                                   cbn [set_past g_x x_pos]; lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m2 g (set_past 1 g) A nxt nxt inp outp start skip skip ni no no ti to how (g_eof g)
                past 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields Hmem Hz Hdisj Hrng MU2'' WM2
                GH2 _ (pr_past_fields addr g inp outp nxt start skip ni no how (g_eof g) past rst ao Hfields Hm)
                Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply ur_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
Qed.

Lemma ur_exit_at18 : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  ur_inv st m g -> lft = len0 - zlen acc -> 0 <= lft ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = lft -> u8arr usegs m (Bf + zlen acc) rest ->
  x_pos (g_x g) + lft <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc -> g_eof g <> 0 -> 0 < lft ->
  evt usegs (Q (pr_fin (g, acc, lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz (zlen acc)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz lft) (wz (Bf + zlen acc)) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x18a44) fc None m (seg_rom usegs)).
Proof using HB HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE CLAWS zri_frame zrd_frame law_below LAWS Hs96 stack_of.
  intros g st m acc rest lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 F fc
    Hinv Elft Hl0 Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc HE0 HL0.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (ur_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (ur_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & _ & Eef & _). subst eof.
  assert (Hrd : rd_arr usegs m Bf len0 -> True) by (intros; exact I).
  unfold pr_fin. cbn [fst snd].
  assert (L0 : lft <> 0) by lia. assert (E0 : g_eof g <> 0) by exact HE0.

    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grd_exit_eof18 with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := zlen acc);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia | (left; lia) | (right; lia) | idtac "LEFTGOAL"; match goal with |- ?T => idtac T end; fail]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    assert (MU2'' : munch [(A, A + 184)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    eapply (ur_exit st m m2 g (set_past 1 g) acc); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                   exact (pr_past_er g Her)|
                                                   exact (ur_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                   | exact Hm| rewrite (ur_used0 (set_past 1 g) Hseek);
                                                   cbn [set_past g_x x_pos]; lia| lia| | exact Hfd| exact Hp0| exact Hfc].
    + refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m2 g (set_past 1 g) A nxt nxt inp outp start skip skip ni no no ti to how (g_eof g)
                past 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields Hmem Hz Hdisj Hrng MU2'' WM2
                GH2 _ (pr_past_fields addr g inp outp nxt start skip ni no how (g_eof g) past rst ao Hfields Hm)
                Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
      eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
      cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
    + eapply bytes_at_transport; [exact (proj1 Hb)| exact MU2|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
    + exists (gz_bytes acc ++ rest).
      split; [unfold gz_bytes; rewrite length_app, length_map; unfold zlen in *; lia|].
      apply ur_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
      * unfold gz_bytes. rewrite length_map. eapply u8arr_transport; [exact Hu| exact MU2| exact WM2|].
        cbn [disjoint_from]. split; [|exact I]. unfold zlen in *. unfold GZ_STATE_SIZE in DA. lia.
Qed.

Lemma ur_rel : forall st m g, ur_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ s_ain (g_strm g) = 0 /\ skip = g_skip g.
Proof using.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|]. split; [exact Eain| exact Hsk].
Qed.

Lemma ur_zs_out : forall (m : mem) S ni ai ti no ao to p1 p2,
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof using DECOMP HA0 Hlo0 HspE HlenE HenvE Hsp63 g0 Hsd Hs96 LAWS CLAWS zri_frame zrd_frame law_below stack_of.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply GzContractsRs.rw_cells_app_rs in H. destruct H as [_ H]. apply GzContractsRs.rw_cells_app_rs in H.
  destruct H as [H _]. exact H.
Qed.

Lemma ur_dec : forall (g : G) (st : St) (m : mem) (Bo k : Z)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G * list Z * Z -> St -> machine_state -> Prop),
  ur_inv st m g -> g_how g = GZIP -> x_have (g_x g) = 0 -> s_aout (g_strm g) = k -> 0 <= k < 2 ^ 31 ->
  0 <= Bo < 2 ^ 63 -> rw_cells usegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz k)] -> frm0 fc ->
  (forall (g1 : G) (r : Z) (st1 : St) (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     ur_inv st1 m1 g1 -> frm0 fc1 -> same_pos g g1 -> (r = 0 \/ r = -1) -> (r = 0 -> g_eof g1 = 1) ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K (g1, [], r) st1
       (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz r) a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz PC_GRD_MDEC) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_decomp gops gfuel g true) st K
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz A) a1 a2 a3 a4 a5 a6 a7
             s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GRD_DECOMP) fc None m (seg_rom usegs)).
Proof using DECOMP HA0 Hlo0 HspE HlenE HenvE Hsp63 g0 Hsd Hs96 LAWS CLAWS zri_frame zrd_frame law_below stack_of.
  intros g st m Bo k s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Hhv0 Eao Hk HBo Hc Hfc KK.
  pose proof INV as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok & Hcl).
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile _] _].
  pose proof (DECOMP g A Bo true Ehow Hhv0 ltac:(lia) HBo) as DC. unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GRD_DECOMP) with (wz (gzio_pc_u FGz_decomp)).
    eapply DC; [exact (ur_call_env st m g INV)| | rewrite ur_sp'; lia| exact ur_sp_mod| exact Hfc].
    cbv beta. split; [unfold rd_live; exact (conj (conj Hgz0 eq_refl) (conj Hm (conj Her Hrok)))|].
    rewrite Eao. exact Hc. }
  intros [[g1 got] r] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [[(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]] [Heof1 Hgot]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1, Heof1, Hgot.
  rewrite ret_pc_even by (unfold PC_GRD_MDEC; lia).
  destruct (ur_call_ret st st2 m m2 g g1 INV Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
  subst got c0. rewrite pa_gzw_wz.
  eapply KK; [exact Hinv2| exact Hfc2| exact Hpos1| exact Hr| exact Heof1| exact Hagree].
Qed.

Lemma ur_wv : forall (m m' : mem) x, m x = m' x -> wview usegs m x = wview usegs m' x.
Proof using A sp. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma ur_mid : forall (m m' : mem) lo1 hi1 lo2 hi2,
  munch [(lo1, hi1); (lo2, hi2)] m m' -> wmono usegs m m' ->
  exists mm : mem, munch [(lo2, hi2)] m mm /\ wmono usegs m mm /\ munch [(lo1, hi1)] mm m' /\ wmono usegs mm m'.
Proof using A sp.
  intros m m' lo1 hi1 lo2 hi2 MU WM.
  exists (fun x => if (lo2 <=? bv_unsigned x) && (bv_unsigned x <? hi2) then m' x else m x).
  split; [|split; [|split]].
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. cbv beta.
    destruct ((lo2 <=? bv_unsigned x) && (bv_unsigned x <? hi2)) eqn:E; [|reflexivity].
    exfalso. apply Hx. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  - intros x Hx. destruct ((lo2 <=? bv_unsigned x) && (bv_unsigned x <? hi2)) eqn:E.
    + rewrite (ur_wv _ m' x) by (cbv beta; rewrite E; reflexivity). apply WM. exact Hx.
    + rewrite (ur_wv _ m x) by (cbv beta; rewrite E; reflexivity). exact Hx.
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx1 _]. cbv beta.
    destruct ((lo2 <=? bv_unsigned x) && (bv_unsigned x <? hi2)) eqn:E; [reflexivity|].
    apply MU. cbn [outside]. split; [exact Hx1| split; [|exact I]].
    intros [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. rewrite H1, H2 in E. discriminate E.
  - intros x Hx. destruct ((lo2 <=? bv_unsigned x) && (bv_unsigned x <? hi2)) eqn:E.
    + rewrite (ur_wv _ m' x) in Hx by (cbv beta; rewrite E; reflexivity). exact Hx.
    + rewrite (ur_wv _ m x) in Hx by (cbv beta; rewrite E; reflexivity). apply WM. exact Hx.
Qed.

Lemma ur_munch_own2 : forall m m' g, A = addr (g_self g) ->
  munch [(A, A + 184); (bv_unsigned sp - 80, bv_unsigned sp)] m m' ->
  munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m'.
Proof using HA0 Hlo0 HspE HlenE Hs96 stack_of.
  intros m m' g Hfile MU. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [H1 [H2 _]]. rewrite <- Hfile in H2.
  unfold GZ_STATE_SIZE in H2. split; [lia| split; [lia| exact I]].
Qed.

Lemma ur_local2 : forall st m m' g g', ur_inv st m g ->
  munch [(A, A + 184); (bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> ur_inv st m' g'.
Proof using HA0 Hlo0 HspE HlenE LAWS Hs96 stack_of.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Henv (ur_munch_own2 m m' g Hfile MU) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))).
Qed.

(** The copy loop. *)
(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of a gzip member's input. *)
Lemma ur_err : forall (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  ur_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> frm0 fc ->
  (forall (g' : G) (st1 : St) (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     ur_inv st1 m1 g' -> frm0 fc1 -> err_result g Z_BUF_ERROR g' ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K g' st1 (MS (mkR (wz 0x18aa8) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4
                       a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F1 (wz 0x18aa8) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz 0x18aa8) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5))
             (wz 0x102b0) a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof using ERR Hse rd_frame zri_keeps HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE g0 CLAWS LAWS Hs96 stack_of law_below.
  intros g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K Hinv Ehow0 Heof1 Hfc KK. laws.
  pose proof Hinv as (Henv0 & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  pose proof (ur_call_env st m g Hinv) as Henv.
  destruct (ur_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  assert (Hs : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow0 in E. unfold GZIP, LOOK in E. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof Hfields as (F1 & F2 & _).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F1 Hs) as (pi & Epi & Einp). destruct (F2 Hol) as (po & Epo & Eoutp).
  destruct (Hz1 Hs) as (i & Ezi).
  pose proof Hmem as (_ & _ & _ & Hpath & _).
  pose proof (UngErr.gz_fp_rlive addr dblocks iblocks g pi po i Hs Epi Epo Ezi) as Efp.
  assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                       (fp_of addr (UngErr.rerr_rest iblocks g pi po i))).
  { pose proof Hdisj as D. rewrite Efp in D. cbn [ivs_disjoint] in D. destruct D as [D _].
    rewrite Forall_forall in D |- *. intros iv Hiv.
    unfold UngErr.rerr_rest, fp_of in Hiv. rewrite map_app in Hiv. cbn [map app fst snd] in Hiv.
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
  pose proof (Lperm _ _ _ _ _ _ _ _ (UngErr.rerr_perm dblocks iblocks g pi po i Hs Epi Epo Ezi) Henv) as Henv'.
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) 0x102b0 (UngErr.rerr_rest iblocks g pi po i)
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(lia) ltac:(lia) Hplen
                ltac:(unfold UngErr.rerr_rest; cbn [app]; right; right; left; reflexivity) HOr Hmok Hmr) as EC.
  cbv zeta in EC. rewrite <- Hfile in EC. unfold call_contract in EC.
  destruct (UPDecomp.ud_lit_eof m MI) as (Lc & Lro & Lsl).
  change UPDecomp.UGDC_MSG_EOF with 0x102b0 in Lc, Lro, Lsl.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite ur_sp'; lia| exact ur_sp_mod| exact Hfc].
    cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Hpc)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  rewrite ret_pc_even by lia.
  pose proof Herr' as Herr0.
  pose proof Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (Permutation_sym (UngErr.rerr_perm dblocks iblocks (set_msg msg' (set_err err' (set_have have' g))) pi po i
                                    Hs Epi Epo Ezi)) Henv2) as Henv5.
  assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A
                    (set_msg msg' (set_err err' (set_have have' g)))).
  { rewrite Hfile in Hzs, Hz, Hk2, GH2, Hmsg2 |- *.
    exact (UPSkip.rerr_rel0 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zri_keeps m m2 g
             (set_msg msg' (set_err err' (set_have have' g))) Z_BUF_ERROR pi po i nxt inp outp start skip ni no ti to
             how eof past rst ao pad0 pad1 p1 p2 Hs Hm Eain Epi Epo Ezi Hzs Hfields Hmem Hz Hdisj Hrng Hk2
             Herr0 GH2 Hmsg2). }
  assert (Hgf2 : gzh s' m2 A (Some (set_msg msg' (set_err err' (set_have have' g))))).
  { split; [split; [exact Hfile| exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [exact (UngErr.rerr_ok g _ Z_BUF_ERROR Hgok Herr0 ltac:(unfold in_int, Z_BUF_ERROR; lia))| split; lia]. }
  assert (Her2 : gz_er (Some (set_msg msg' (set_err err' (set_have have' g))))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g have' err' msg' (Her g eq_refl) Hm Eerr' (fun _ => conj Heof1 Ehow0) Ehave' Hmo' Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (set_msg msg' (set_err err' (set_have have' g)))) s').
  { intros g1 E Hm1. injection E as <-. eapply rd_frame; [exact Hfr2|]. exact (Hrok g eq_refl Hm). }
  destruct (ur_call_ret st s' m m2 g _ Hinv Hfr2 Henv5 Hgf2 Her2 Hm Hrok2) as [Hinv2 Hagree].
  eapply KK; [exact Hinv2| exact Hfc2| exact Herr0| exact Hagree].
Qed.

Lemma ur_main : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (len buf got : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  len = len0 - zlen acc -> buf = Bf + zlen acc -> got = zlen acc ->
  ur_inv st m g -> 0 < len ->
  u8arr usegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len -> u8arr usegs m buf rest ->
  x_pos (g_x g) + len <= gz_used g0 + len0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM usegs (gz_read_loop gops gfuel n g len acc) st (fun x s' ms' => evt usegs (Q (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len) (wz buf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof using ERR DECOMP Hse Hsd rd_frame zri_keeps HB HBfs Hlen0 HBf63 HBf HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE FETCHC CLAWS zri_frame zrd_frame law_below LAWS Hsf Hs96 stack_of gunr_munr gbind_mbind gret_mret.
  induction n as [|n IH]; intros g st m acc rest len buf got ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    F fc Elen Ebuf Egot Hinv Hl Hb Hrl Hu Hpos Hseek Hfd Hp0 Hfc.
  { cbn [gz_read_loop]. apply ur_implM_gunr. }
  subst len buf got.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof (ur_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hcl).
  destruct (ur_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & _ & Eain & _ & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  unfold in_int in Ok11, Ok9. pose proof HB as HB'. unfold POS_MAX in Ok3, HB'.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & Ehw & Eef & _).
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HWfr : Forall (fun iv => disjoint_from [(bv_unsigned sp - 80, bv_unsigned sp)] (fst iv) (snd iv - fst iv))
                        (gz_fp addr dblocks iblocks g)).
  { eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  laws.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - (* [out] empty: n stored at sp + 12, then the test of eof *)
    eapply implM_evt.
    { eapply grm_to_zero with (A := A) (lo := lo) (have := x_have (g_x g));
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & FR1 & STK1 & GH1 &
                MU1 & WM1 & MI1).
    assert (MU1w : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ [Hx _]].
      split; [exact Hx| exact I]. }
    assert (Hgf1 : gzh st m1 A (Some g)).
    { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact HWfr]. }
    pose proof (ur_local st m m1 g g Hinv MU1w WM1 MI1 FR1 Hgf1 Her Hm Hrok eq_refl) as Hinv1.
    assert (Hag1 : forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x).
    { intros x Hx. apply MU1. cbn [outside]. split; [lia| exact I]. }
    assert (Hb1 : u8arr usegs m1 Bf (gz_bytes acc)).
    { eapply (GzCall.u8arr_agree usegs); [exact Hb|]. intros x Hx. apply Hag1.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
    assert (Hu1 : u8arr usegs m1 (Bf + zlen acc) rest).
    { eapply (GzCall.u8arr_agree usegs); [exact Hu|]. intros x Hx. apply Hag1. lia. }
    destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + (* gz_fetch (LOOK, or len < 2 size), then the loop again *)
      assert (HWF : (g_how g = LOOK \/ len0 - zlen acc < g_size g * 2) \/
                    (g_how g = GZIP /\ g_size g * 2 <= len0 - zlen acc)).
      { destruct Ehow as [E|(E & _ & _)]; [left; left; exact E|].
        destruct (Z_lt_le_dec (len0 - zlen acc) (g_size g * 2)); [left; right; lia| right; split; [exact E| lia]]. }
      destruct HWF as [HW|HW].
      apply ur_read_fetch; [lia| exact Hh0| exact He0| exact HW|].
      eapply implM_evt.
      { eapply grm_to_fetch with (A := A) (eof := eof) (how := how) (have := x_have (g_x g));
          first [exact GH1 | lia | (unfold LOOK, GZIP in *; lia)]. }
      intros ms2 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc_u FGz_fetch)).
        eapply FC; [exact (ur_call_env st m1 g Hinv1)|
                    cbv beta; unfold rd_live; exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite ur_sp'; lia| exact ur_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms3 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GRD_MFETCH; lia).
      destruct (ur_call_ret st st2 m1 m2 g g1 Hinv1 Hfr2 Henv2 Hgf2 Her1 Hm1 Hrok1) as [Hinv2 Hagree].
      assert (Hb2 : u8arr usegs m2 Bf (gz_bytes acc)).
      { eapply (GzCall.u8arr_agree usegs); [exact Hb1|]. intros x Hx. apply Hagree.
        unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
      assert (Hu2 : u8arr usegs m2 (Bf + zlen acc) rest).
      { eapply (GzCall.u8arr_agree usegs); [exact Hu1|]. intros x Hx. apply Hagree. lia. }
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct Hr as [Er|Er]; subst r1.
      * replace (0 =? -1) with false by reflexivity. cbv iota.
        eapply implM_evt; [eapply grm_fetch_ok; lia|]. intros ms4 ->.
        eapply IH; [reflexivity| reflexivity| reflexivity| exact Hinv2| lia| exact Hb2| exact Hrl| exact Hu2|
                    rewrite (proj1 Hpos1); exact Hpos| rewrite (proj1 (proj2 Hpos1)); exact Hseek|
                    rewrite (same_pos_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
      * replace (-1 =? -1) with true by reflexivity.
        pose proof Hinv2 as (_ & _ & _ & Hgf3 & _).
        destruct Hgf3 as [[_ Hrel3] Hok3]. destruct (Hok3 g1 eq_refl) as [Hgok3 _].
        pose proof Hgok3 as (Ok31 & _).
        destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 &
                           ao3 & q0 & q1 & q2 & q3 & Hhead3 & _).
        destruct (Z.eq_dec (x_have (g_x g1)) 0) as [H10|H10].
        -- replace (true && (x_have (g_x g1) =? 0)) with true by (rewrite H10; reflexivity). cbv iota.
           pose proof Hhead3 as GH3. rewrite H10 in GH3.
           eapply evt_mono; [eapply grm_fetch_err with (A := A); first [exact GH3 | lia]|].
           intros ms4 (d0 & d1 & d2 & d3 & ->).
           eapply (ur_exit_at g1 st2 m2 acc rest); [exact Hinv2| reflexivity| lia| exact Hb2| exact Hrl| exact Hu2|
                    rewrite (proj1 Hpos1); exact Hpos| rewrite (proj1 (proj2 Hpos1)); exact Hseek|
                    rewrite (same_pos_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
        -- replace (true && (x_have (g_x g1) =? 0)) with false by (rewrite (proj2 (Z.eqb_neq _ _) H10); reflexivity).
           cbv iota.
           eapply implM_evt; [eapply grm_fetch_err_more with (A := A); first [exact Hhead3 | exact H10 | lia]|].
           intros ms4 (d0 & d1 & d2 & d3 & ->).
           eapply IH; [reflexivity| reflexivity| reflexivity| exact Hinv2| lia| exact Hb2| exact Hrl| exact Hu2|
                       rewrite (proj1 Hpos1); exact Hpos| rewrite (proj1 (proj2 Hpos1)); exact Hseek|
                       rewrite (same_pos_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
      * (* GZIP, 2 size <= len: gz_decomp into the caller's buffer *)
        destruct HW as [Egz Hsz2].
        apply ur_read_gzip; [lia| exact Hh0| exact He0| rewrite Egz; unfold GZIP, LOOK; lia|
                             rewrite Egz; unfold GZIP, COPY; lia| lia|].
        assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
        { rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size.
          cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *. split; [lia| exact I]. }
        assert (Hmem1 : gz_mem usegs addr dblocks iblocks m1 g inp outp ni).
        { eapply gzm_away; [exact Hfields| exact Hmem| exact Eain| exact MU1| exact WM1| exact HWfr]. }
        assert (Hz1 : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m1 (A + GZ_OFF_STRM) g ti to).
        { rewrite Hfile in Hz |- *.
          eapply gzz_away; [exact zrd_frame| exact zri_frame| exact Hz| exact MU1| exact WM1| exact HWfr]. }
        eapply implM_evt.
        { eapply grm_to_gzip with (A := A) (lo := lo) (len := len0 - zlen acc) (buf := Bf + zlen acc) (got := zlen acc);
            first [exact HAlo | exact GH1 | exact ZS1 | exact MI1 | (rewrite Egz in Ehw; unfold GZIP in Ehw; lia) | lia | idtac "LEFTG"; match goal with |- ?T => idtac T end; fail]. }
        intros ms2 (b1' & b2' & b3' & m2 & -> & GH2 & ZP2 & MU2 & WM2 & MI2).
        assert (MU2' : munch [(A, A + 184)] m1 m2).
        { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
          split; [lia| exact I]. }
        assert (MU2'' : munch [(A, A + 184); (bv_unsigned sp - 80, bv_unsigned sp)] m1 m2).
        { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
          split; [lia| exact I]. }
        assert (FR2 : grd_frame m2 sp ra s0 s1 s2 s3 s4 s5 s6).
        { destruct FR1 as [j1 FR1]. exists j1. eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2|].
          cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
        set (ga := set_aout (len0 - zlen acc) g).
        assert (Hgfa : gzh st m2 A (Some ga)).
        { refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                    st m1 m2 g ga A nxt nxt inp outp start skip skip ni no (Bf + zlen acc) ti to how
                    eof past past rst ao (len0 - zlen acc) pad0 pad1 p1 p2 Hfile
                    (pr_aout_ok g (len0 - zlen acc) Hgok Hm ltac:(lia)) HA0 HA63 Hfields Hmem1 Hz1 Hdisj Hrng MU2' WM2 _ _
                    (pr_aout_fields addr g (len0 - zlen acc) inp outp nxt start skip ni no how eof
                       past rst ao (Bf + zlen acc) (len0 - zlen acc) Hfields Hm)
                    Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
          - unfold ga. cbn [set_aout set_strm g_x x_have x_pos g_mode g_fd g_path g_size g_want g_direct g_seek g_err
                            g_self g_msg g_level g_strategy].
            exact GH2.
          - change (s_ain (g_strm ga)) with (s_ain (g_strm g)). rewrite Eain. exact ZP2. }
        pose proof (ur_local2 st m1 m2 g ga Hinv1 MU2'' WM2 MI2 FR2 Hgfa (pr_aout_er g _ Her) Hm
                      (ur_rd_same g ga st Hrok eq_refl eq_refl) eq_refl) as Hinva.
        eapply (ur_dec ga st m2 (Bf + zlen acc) (len0 - zlen acc)); [exact Hinva| exact Egz| exact Hh0| reflexivity| lia|
                                                                   lia| exact (ur_zs_out m2 _ _ _ _ _ _ _ _ _ ZP2)| exact Hfc|].
        intros g1 r st1 m3 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv3 Hfc1 Hpos1 Hr Heof1 Hagree.
        destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). unfold ga in P1, P2, P3, P4, P5.
        cbn [set_aout set_strm g_x x_have x_pos g_seek g_skip g_fd] in P1, P2, P3, P4, P5.
        rewrite Hh0 in P4. cbv beta. cbn [fst snd].
        rewrite (pr_dec0 g1 P4). rewrite P4, Z.sub_0_r, app_nil_r.
        assert (Hb2 : u8arr usegs m3 Bf (gz_bytes acc)).
        { eapply (GzCall.u8arr_agree usegs); [eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]|].
          - cbn [disjoint_from]. split; [|exact I]. unfold gz_bytes. rewrite length_map. unfold zlen in *.
            unfold GZ_STATE_SIZE in DA. lia.
          - intros x Hx. apply Hagree. unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
        assert (Hu2 : u8arr usegs m3 (Bf + zlen acc) rest).
        { eapply (GzCall.u8arr_agree usegs); [eapply u8arr_transport; [exact Hu1| exact MU2| exact WM2|]|].
          - cbn [disjoint_from]. split; [|exact I]. unfold GZ_STATE_SIZE in DA. lia.
          - intros x Hx. apply Hagree. lia. }
        pose proof Hinv3 as (_ & _ & FR3 & _ & Her3 & Hm3 & Hrok3 & _).
        destruct (ur_stk st1 m3 g1 Hinv3) as [STK3 MI3].
        destruct (ur_rel st1 m3 g1 Hinv3) as (nxt3 & inp3 & outp3 & skip3 & ni3 & no3 & ti3 & to3 & rst3 & ao3 & q0 & q1 &
          r1' & r2' & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3 & Hfile3 & Hgok3 & HA633 & Eain3 & Esk3).
        pose proof Hgok3 as (_ & _ & Ok3' & _).
        unfold POS_MAX in Ok3'.
        assert (GHd : rw_cells usegs m3 A
                  (gz_head 0 nxt3 (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                           inp3 outp3 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1) (g_level g1)
                           (g_strategy g1) rst3 skip3 (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 q0) q1))
          by (rewrite <- P4; exact Hhead3).
        pose proof Hinv3 as (Henv3 & _).
        pose proof (law_below _ _ _ _ _ _ _ Henv3) as Hbelow3.
        change (fp_of addr (own (Some g1))) with (gz_fp addr dblocks iblocks g1) in Hbelow3.
        assert (HWfr3 : Forall (fun iv => disjoint_from [(bv_unsigned sp - 80, bv_unsigned sp)] (fst iv) (snd iv - fst iv))
                              (gz_fp addr dblocks iblocks g1)).
        { eapply Forall_impl; [|exact Hbelow3]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
          split; [lia| exact I]. }
        pose proof Hinv3 as (_ & _ & _ & Hgf3 & _).
        destruct Hr as [-> | ->].
        -- replace ((len0 - zlen acc =? 0) || (0 =? -1)) with false
             by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia). cbv iota.
           apply ur_implM_of_evt. eapply evt_mono;
             [eapply grm_dec_more with (A:=A) (lo:=lo) (k:=0) (len:=len0 - zlen acc) (buf:=Bf + zlen acc)
                (got:=zlen acc); first [exact HAlo|exact FR3|exact STK3|exact GHd|exact MI3|lia]|].
           intros ms4 (ra4&y0&y1&y2&e0&e1&e2&e3&e4&e5&e6&e7&y3&y4&y5&y6&m4&->&FR4&STK4&GH4&MU4&WM4&MI4).
           rewrite Z.sub_0_r, !Z.add_0_r in *.
           destruct (ur_mid m3 m4 A (A + 136) (bv_unsigned sp - 80) (bv_unsigned sp) MU4 WM4) as (mm & MUa & WMa & MUb & WMb).
           assert (Hmemm : gz_mem usegs addr dblocks iblocks mm g1 inp3 outp3 ni3).
           { eapply gzm_away; [exact Hfields3| exact Hmem3| exact Eain3| exact MUa| exact WMa| exact HWfr3]. }
           assert (Hzm : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout mm (A + GZ_OFF_STRM) g1 ti3 to3).
           { rewrite Hfile3 in Hz3 |- *.
             eapply gzz_away; [exact zrd_frame| exact zri_frame| exact Hz3| exact MUa| exact WMa| exact HWfr3]. }
           assert (ZS4 : rw_cells usegs m4 (A + GZ_OFF_STRM) (zs_head ni3 (s_ain (g_strm g1)) ti3 no3 ao3 to3 r1' r2')).
           { rewrite Eain3. eapply rw_cells_transport; [exact Hzs3| exact MU4| exact WM4|].
             rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *.
             split; [lia| split; [lia| exact I]]. }
           assert (Hgf4 : gzh st1 m4 A (Some g1)).
           { idtac "PRREL". 
             eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                       st1 mm m4 g1 g1 A); try reflexivity;
               first [exact Hfile3| exact Hgok3| exact HA633| exact Hfields3| exact Hmemm| exact Hzm| exact Hdisj3|
                      exact Hrng3| exact WMb| exact ZS4| exact Eain3| lia| idtac].
             - eapply munch_weaken; [|exact MUb]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
               split; [lia| exact I].
             - rewrite P4. exact GH4. }
           assert (MU4w : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m3 m4) by exact MU4.
           pose proof (ur_local st1 m3 m4 g1 g1 Hinv3 MU4w WM4 MI4 FR4 Hgf4 Her3 Hm3 Hrok3 eq_refl) as Hinv4.
           assert (Hb4 : u8arr usegs m4 Bf (gz_bytes acc)).
           { eapply u8arr_transport; [exact Hb2| exact MU4| exact WM4|]. cbn [disjoint_from].
             unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA.
             split; [lia| split; [lia| exact I]]. }
           assert (Hu4 : u8arr usegs m4 (Bf + zlen acc) rest).
           { eapply u8arr_transport; [exact Hu2| exact MU4| exact WM4|]. cbn [disjoint_from].
             unfold zlen in *. unfold GZ_STATE_SIZE in DA. split; [lia| split; [lia| exact I]]. }
           eapply IH; [reflexivity| reflexivity| reflexivity| exact Hinv4| lia| exact Hb4| exact Hrl| exact Hu4|
                       rewrite P1; exact Hpos| rewrite P2; exact Hseek| rewrite P5; exact Hfd| rewrite P1; exact Hp0|
                       exact Hfc1].
        -- replace ((len0 - zlen acc =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
           cbv iota.
           eapply evt_mono;
             [eapply grm_dec_stop with (A:=A) (lo:=lo) (k:=0) (r:=-1) (len:=len0 - zlen acc) (buf:=Bf + zlen acc)
                (got:=zlen acc); first [exact HAlo|exact FR3|exact STK3|exact GHd|exact MI3|lia]|].
           intros ms4 (e0&e1&e2&e3&e4&e5&m4&->&FR4&STK4&GH4&MU4&WM4&MI4).
           rewrite Z.sub_0_r, !Z.add_0_r in *.
           destruct (ur_mid m3 m4 A (A + 136) (bv_unsigned sp - 80) (bv_unsigned sp) MU4 WM4) as (mm & MUa & WMa & MUb & WMb).
           assert (Hmemm : gz_mem usegs addr dblocks iblocks mm g1 inp3 outp3 ni3).
           { eapply gzm_away; [exact Hfields3| exact Hmem3| exact Eain3| exact MUa| exact WMa| exact HWfr3]. }
           assert (Hzm : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout mm (A + GZ_OFF_STRM) g1 ti3 to3).
           { rewrite Hfile3 in Hz3 |- *.
             eapply gzz_away; [exact zrd_frame| exact zri_frame| exact Hz3| exact MUa| exact WMa| exact HWfr3]. }
           assert (ZS4 : rw_cells usegs m4 (A + GZ_OFF_STRM) (zs_head ni3 (s_ain (g_strm g1)) ti3 no3 ao3 to3 r1' r2')).
           { rewrite Eain3. eapply rw_cells_transport; [exact Hzs3| exact MU4| exact WM4|].
             rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *.
             split; [lia| split; [lia| exact I]]. }
           assert (Hgf4 : gzh st1 m4 A (Some g1)).
           { idtac "PRREL". 
             eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                       st1 mm m4 g1 g1 A); try reflexivity;
               first [exact Hfile3| exact Hgok3| exact HA633| exact Hfields3| exact Hmemm| exact Hzm| exact Hdisj3|
                      exact Hrng3| exact WMb| exact ZS4| exact Eain3| lia| idtac].
             - eapply munch_weaken; [|exact MUb]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
               split; [lia| exact I].
             - rewrite P4. exact GH4. }
           assert (MU4w : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m3 m4) by exact MU4.
           pose proof (ur_local st1 m3 m4 g1 g1 Hinv3 MU4w WM4 MI4 FR4 Hgf4 Her3 Hm3 Hrok3 eq_refl) as Hinv4.
           assert (Hb4 : u8arr usegs m4 Bf (gz_bytes acc)).
           { eapply u8arr_transport; [exact Hb2| exact MU4| exact WM4|]. cbn [disjoint_from].
             unfold gz_bytes. rewrite length_map. unfold zlen in *. unfold GZ_STATE_SIZE in DA.
             split; [lia| split; [lia| exact I]]. }
           assert (Hu4 : u8arr usegs m4 (Bf + zlen acc) rest).
           { eapply u8arr_transport; [exact Hu2| exact MU4| exact WM4|]. cbn [disjoint_from].
             unfold zlen in *. unfold GZ_STATE_SIZE in DA. split; [lia| split; [lia| exact I]]. }
           eapply (ur_exit_at g1 st1 m4 acc rest); [exact Hinv4| reflexivity| lia| exact Hb4| exact Hrl| exact Hu4|..|
                                                    exact Hfc1].
           all: first [rewrite P1; exact Hpos | rewrite P2; exact Hseek | rewrite P5; exact Hfd | rewrite P1; exact Hp0].
    + (* at the end of the input *)
      apply ur_read_end; [exact Hh0| exact He| exact Eain|].
      assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
      { rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size.
        cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *. split; [lia| exact I]. }
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      2: { apply ur_implM_gret. apply evt_done.
           assert (Hne : g_how g <> 2 \/ g_err g <> 0).
           { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
           eapply evt_mono.
           { eapply grm_eof_skip with (A := A) (lo := lo) (have := x_have (g_x g)).
             all: try exact GH1. all: try exact ZS1. all: try exact HAlo. all: try exact 0. all: try lia.
             all: try (assert (Hie : in_int (g_err g)) by (unfold gz_ok in Hgok; tauto); unfold in_int in Hie; lia).
             all: try (unfold GZIP, Z_OK in *; lia).
             }
           intros ms5 (ue0 & ue1 & ->).
           eapply (ur_exit_at18 g st m1 acc rest); [exact Hinv1| reflexivity| lia| exact Hb1| exact Hrl| exact Hu1|
                                                   exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc| exact He| lia]. }
      apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
      assert (Heof1 : g_eof g = 1).
      { first [lia | (pose proof Hgok as Hgk; unfold gz_ok in Hgk; lia) | (destruct (Her g eq_refl Hm) as (_ & _ & _ & HE1 & _); first [apply HE1; lia | lia])]. }
      eapply implM_evt.
      { eapply grm_eof_err with (A := A) (lo := lo) (have := x_have (g_x g)).
        all: try exact GH1. all: try exact ZS1. all: try exact HAlo. all: try lia.
        all: try (unfold GZIP, Z_OK in *; lia). }
      intros ms2 (q3 & ->).
      change (wz 0x17c8c) with (wz GZ_ERROR_FN).
      eapply (ur_err g st m1); [exact Hinv1| exact Ege1| exact Heof1| exact Hfc|].
      intros g' st1 m2 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv2 Hfc1 Herr0 Hagree.
      apply evt_done.
      assert (Hb2 : u8arr usegs m2 Bf (gz_bytes acc)).
      { eapply (GzCall.u8arr_agree usegs); [exact Hb1|]. intros x Hx. apply Hagree.
        unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
      assert (Hu2 : u8arr usegs m2 (Bf + zlen acc) rest).
      { eapply (GzCall.u8arr_agree usegs); [exact Hu1|]. intros x Hx. apply Hagree. lia. }
      pose proof Herr0 as (h' & e' & mg' & Eg' & _ & _). subst g'.
      eapply evt_cut; [apply grm_err_ret|]. intros ms3 ->.
      eapply (ur_exit_at18 _ st1 m2 acc rest); [exact Hinv2| reflexivity| lia| exact Hb2| exact Hrl| exact Hu2|
                                               exact Hpos| exact Hseek| exact Hfd| exact Hp0| exact Hfc1| | lia].
      cbn [g_eof set_msg set_err set_have set_x]. lia.
  - (* bytes in [out]: copy *)
    apply ur_read_have; [lia| exact Hh|].
    specialize (Hhv Hh).
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    set (k := Z.min (len0 - zlen acc) (x_have (g_x g))) in *.
    assert (Ek : k = Z.min (len0 - zlen acc) (x_have (g_x g))) by reflexivity.
    assert (Hlb : zlen (lsub (b_data (g_out g)) (x_next (g_x g)) k) = k) by (apply ur_lsub_len; lia).
    match goal with |- (if ?cc then evt usegs ?X ?ms0 else implM usegs ?Y ?s0 ?Z ?ms0) =>
      cut (evt usegs (fun ms' => if cc then X ms' else implM usegs Y s0 Z ms') ms0);
      [destruct cc; [exact (fun H => H)| intros H; apply ur_implM_of_evt; exact H]|] end.
    eapply ur_cpy; [exact Hinv| exact Hh| lia| exact Hb| exact Hrl| exact Hu|].
    intros m1 w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 Hinv1 FRn1 Hb1 Hu1. cbv beta.
    fold k in FRn1, Hb1, Hu1 |- *.
    destruct (ur_stk st m1 g Hinv1) as [STK1 MI1].
    pose proof Hinv1 as (_ & _ & _ & Hgf1 & _).
    destruct Hgf1 as [[_ Hrel1] _].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1 &
                       q0 & q1 & r1 & r2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    pose proof Hfields1 as (_ & Fout1 & Fnxt1 & _).
    destruct (Fout1 Hol) as (po1 & Eout1 & Eoutp1).
    pose proof (Fnxt1 Hol (fun _ => Hh)) as Enxt1.
    assert (Hpo1 : In (addr po1, addr po1 + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po1, addr po1 + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po1, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout1]. }
    pose proof Hrng1 as Hrng1'. rewrite Forall_forall in Hrng1'. pose proof (Hrng1' _ Hpo1) as Rpo1. cbn [fst snd] in Rpo1.
    assert (Hie : in_int (g_err g)) by (unfold gz_ok in Hgok; tauto). unfold in_int in Hie.
    match type of Hhead1 with rw_cells _ _ _ (gz_head ?h ?n ?p ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 ?x10 ?x11 ?x12 ?x13 ?x14 ?x15 ?x16
                                                   ?x17 ?x18 ?x19 ?x20 ?x21 ?x22 ?x23 ?x24) =>
    assert (Hpost : forall m2, munch [(A, A + 128)] m1 m2 -> wmono usegs m1 m2 -> mem_inv usegs m2 ->
              grd_frame m2 sp ra s0 s1 s2 s3 s4 s5 s6 ->
              rw_cells usegs m2 A (gz_head (h - k) (n + k) (p + k) x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
                                     x17 x18 x19 x20 x21 x22 x23 x24) ->
              ur_inv st m2 (pr_upd g k) /\
              u8arr usegs m2 Bf (gz_bytes (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) /\
              u8arr usegs m2 (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) (skipn (Z.to_nat k) rest))
    end.
    { intros m2 MU2 WM2 MI2 FR2 GH2.
      assert (MU2w : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m1 m2).
      { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [lia| exact I]. }
      assert (Hgf2 : gzh st m2 A (Some (pr_upd g k))).
      { eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                  st m1 m2 g (pr_upd g k) A); try reflexivity.
        all: first [exact Hfile | exact HA63 | exact Hfields1 | exact Hmem1 | exact Hz1 | exact Hdisj1 | exact Hrng1 |
                    exact WM2 | exact Eain | exact GH2 |
                    exact (pr_upd_ok g k Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia)) |
                    exact (pr_upd_fields addr g k inp1 outp1 nxt1 start1 skip1 ni1 no1 how1 eof1 past1 rst1 ao1 Hfields1 Hm
                             ltac:(lia)) |
                    (eapply munch_weaken; [|exact MU2]; intros x Hx; cbn [outside] in Hx |- *; destruct Hx as [Hx _];
                     split; [lia| exact I]) |
                    (eapply rw_cells_transport; [exact Hzs1| exact MU2| exact WM2|]; rewrite zs_head_size;
                     cbn [disjoint_from]; unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *; split; [lia| exact I]) |
                    lia | idtac "LEFTHGF"; match goal with |- ?T => idtac T end; fail]. }
      split; [exact (ur_local st m1 m2 g (pr_upd g k) Hinv1 MU2w WM2 MI2 FR2 Hgf2 (pr_upd_er g k Her Hm ltac:(lia)) Hm
                    (ur_rd_same g (pr_upd g k) st Hrok eq_refl eq_refl) eq_refl)|].
      pose proof (ur_zlen_app acc (lsub (b_data (g_out g)) (x_next (g_x g)) k)) as Ez.
      split.
      - eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map.
        unfold zlen in Ez, Hlb, Hl, Ek |- *. unfold GZ_STATE_SIZE in DA. lia.
      - rewrite Ez, Hlb. replace (Bf + (zlen acc + k)) with (Bf + zlen acc + k) by lia.
        eapply u8arr_transport; [exact Hu1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
        rewrite length_skipn. unfold GZ_STATE_SIZE in DA. lia. }
    destruct ((len0 - zlen acc - k =? 0) || negb (g_err g =? Z_OK)) eqn:Ec.
    + (* the last copy, or a deferred error: the exit *)
      assert (Hx : len0 - zlen acc - k = 0 \/ g_err g <> 0).
      { apply orb_true_iff in Ec. destruct Ec as [E|E]; [left; apply Z.eqb_eq; exact E|].
        right. apply negb_true_iff in E. apply Z.eqb_neq in E. exact E. }
      eapply evt_cut.
      { eapply grm_cpy_exit with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
          (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HAlo | exact FRn1 | exact STK1 | exact Hhead1 | exact MI1 | exact Hx | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                  -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      destruct (Hpost m2 MU2 WM2 MI2 FR2 GH2) as (Hinv3 & Hb3 & Hu3).
      replace (zlen acc + k) with (zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k)) by (rewrite ur_zlen_app, Hlb; lia).
      replace (Bf + zlen acc + k) with (Bf + zlen (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k))
        by (rewrite ur_zlen_app, Hlb; lia).
      eapply (ur_exit_at (pr_upd g k) st m2 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
        [exact Hinv3| rewrite ur_zlen_app, Hlb; lia| lia| exact Hb3| rewrite length_skipn; lia| exact Hu3|
         unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hseek| exact Hfd|
         unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hfc].
    + (* a copy, then the loop again *)
      assert (Hx : len0 - zlen acc - k <> 0 /\ g_err g = 0).
      { apply orb_false_iff in Ec. destruct Ec as [E1 E2]. apply Z.eqb_neq in E1. apply negb_false_iff in E2.
        apply Z.eqb_eq in E2. exact (conj E1 E2). }
      destruct Hx as [Hx1 Hx2].
      eapply implM_evt.
      { eapply grm_cpy_more with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt1) (len := len0 - zlen acc)
          (buf := Bf + zlen acc) (got := zlen acc) (k := k);
          first [exact HAlo | exact FRn1 | exact STK1 | exact Hhead1 | exact MI1 | exact Hx2 | lia]. }
      intros ms2 H2.
      destruct H2 as (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                      -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      destruct (Hpost m2 MU2 WM2 MI2 FR2 GH2) as (Hinv2 & Hb3 & Hu3).
      eapply (IH (pr_upd g k) st m2 (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k) (skipn (Z.to_nat k) rest));
        [rewrite ur_zlen_app, Hlb; lia| rewrite ur_zlen_app, Hlb; lia| rewrite ur_zlen_app, Hlb; lia| exact Hinv2| lia|
         exact Hb3| rewrite length_skipn; lia| rewrite ur_zlen_app, Hlb in Hu3; rewrite <- Z.add_assoc; exact Hu3| unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia|
         exact Hseek| exact Hfd| unfold pr_upd; cbn [set_pos set_have set_xnext set_x g_x x_pos]; lia| exact Hfc].
Qed.

(** gz_read's entry with [len0 <> 0]: a pending seek (cleared, then gz_skip by its contract), then the copy loop. *)
Lemma ur_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (bs : list byte),
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> g_mode g0 = GZ_READ -> rd_ok rd_eof (Some g0) sE ->
  client c sE sp Bf len0 -> Z.of_nat (length bs) = len0 -> u8arr usegs mE Bf bs -> gz_room (Some g0) len0 ->
  frm0 fc ->
  implM usegs (gz_skip_pending gops gfuel g0) sE
    (fun r s' ms' => if snd r =? -1 then evt usegs (Q (fst r, []) s') ms'
                     else implM usegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                            (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None mE (seg_rom usegs)).
Proof using ERR DECOMP Hse Hsd rd_frame zri_keeps HB HBfs Hlen0 HBf63 HBf HAal HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE SKIPC FETCHC CLAWS zri_frame zrd_frame law_below LAWS Hss Hsf Hs96 skip_stack stack_of gunr_munr gbind_mbind gret_mret.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc bs Hgf Her Hm Hrok Hcl Hbl Hbs Hroom Hfc. laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g0 eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & Ok17 & _).
  unfold in_int in Ok17. unfold POS_MAX in Ok3, Ok16.
  pose proof (Hroom g0 eq_refl) as Hroom'. unfold POS_MAX in Hroom'.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  (* the frame push: the invariant at gz_read's sp, the buffer untouched *)
  assert (Hpush : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono usegs mE m1 -> mem_inv usegs m1 ->
            grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 -> ur_inv sE m1 g0 /\ u8arr usegs m1 Bf bs).
  { intros m1 MU WM MI1 FR1.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c sE mE m1 _ sp tp lo HenvE MU' WM MI1) as [Henv1 Hfr1].
    split.
    - refine (conj Henv1 (conj (Lmono c sE sE mE m1 sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia) (fun x _ => I))
                (conj FR1 (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    - eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _).
  destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
  - (* no skip pending: the copy loop *)
    assert (Es0 : g_seek g0 = 0) by (first [rewrite Ok17, Ek0; reflexivity | lia]).
    unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb].
    apply ur_implM_gret. cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof Hhead as GH0. rewrite Es0 in GH0.
    eapply evt_mono.
    { eapply grd_noseek with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact HAal | exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 H1.
    destruct H1 as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                    -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    pose proof (gz_room_ok g0 len0 Hgok Hroom) as Hroom2. unfold POS_MAX in Hroom2.
    eapply (ur_main gfuel g0 sE m1 [] bs len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia| reflexivity|
      exact Hinv1| lia| unfold gz_bytes; cbn [map]; apply ur_u8arr_nil; lia| exact Hbl| exact Hbs1|
      rewrite (ur_used0 g0 Es0); lia| exact Es0| reflexivity| lia| exact Hfc].
  - (* a skip pending: gz_skip(state) *)
    unfold gz_skip_pending.
    replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    apply ur_implM_of_evt.
    eapply evt_cut.
    { eapply grd_seek_pre with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact HAal | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    destruct (Hpush m1 MU1 WM1 MI1 FR1) as [Hinv1 Hbs1].
    eapply evt_cut.
    { eapply grd_seek_skip with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact FR1 | exact STK1 | exact GH1 | exact MI1 | lia]. }
    intros ms2 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2 & ->).
    apply evt_done.
    pose proof (gz_room_ok g0 len0 Hgok Hroom) as Hroom2. unfold POS_MAX in Hroom2.
    assert (Hroom0 : x_pos (g_x g0) + g_skip g0 <= POS_MAX) by (unfold POS_MAX; lia).
    pose proof (SKIPC g0 A ltac:(lia) Hroom0) as SK.
    unfold call_contract in SK.
    pose proof Hinv1 as (_ & _ & _ & Hgf1 & _).
    eapply implM_mono.
    { eapply SK; [exact (ur_call_env sE m1 g0 Hinv1)| | rewrite ur_sp'; lia| exact ur_sp_mod| exact Hfc].
      cbv beta. unfold rd_live, at_file.
      exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok))). }
    intros [g1 rr] st3 ms3 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                       -> & Hfc3 & Henv3 & Hfr3 & Hk3 & Hres).
    destruct Hres as [(Ec0 & Hr & Hm1 & Hgf3 & Her3 & Hrok3) (Hp1 & Hf1 & Hk1 & Hsz1 & Hmono1)].
    cbn [fst snd] in Ec0, Hr, Hm1, Hgf3, Her3, Hrok3, Hp1, Hk1, Hf1, Hmono1.
    rewrite ret_pc_even by (unfold PC_GRD_SKIPRET; lia).
    destruct (ur_call_ret sE st3 m1 m3 g0 g1 Hinv1 Hfr3 Henv3 Hgf3 Her3 Hm1 Hrok3) as [Hinv3 Hagree].
    assert (Hbs3 : u8arr usegs m3 Bf bs).
    { eapply (GzCall.u8arr_agree usegs); [exact Hbs1|]. intros x Hx. apply Hagree. lia. }
    pose proof (gz_used_ok g0 Hgok) as Hused0.
    subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
    destruct Hr as [Er|Er]; subst rr.
    + replace (0 =? -1) with false by reflexivity. cbv iota.
      specialize (Hk1 eq_refl).
      pose proof Hinv3 as (_ & _ & _ & Hgf4 & _). destruct Hgf4 as [_ Hok4]. destruct (Hok4 g1 eq_refl) as [Hgok4 _].
      pose proof Hgok4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok417 & _).
      assert (Hs1 : g_seek g1 = 0) by (first [rewrite Ok417, Hk1; reflexivity | lia]).
      eapply implM_evt.
      { eapply grd_skip_ok. all: exact (wz 0). }
      cbv beta. let n := numgoals in idtac "NGOALS" n.
      match goal with |- ?T => idtac "SKGOAL" T end.
      intros ms4 Hms4. destruct Hms4 as [a1' Hms4]. subst ms4.
      eapply (ur_main gfuel g1 st3 m3 [] bs len0 Bf 0); [unfold zlen; cbn; lia| unfold zlen; cbn; lia| reflexivity|
        exact Hinv3| lia| unfold gz_bytes; cbn [map]; apply ur_u8arr_nil; lia| exact Hbl| exact Hbs3|
        rewrite Hused0; lia| exact Hs1| exact Hf1| lia| exact Hfc3].
    + replace (-1 =? -1) with true by reflexivity. cbv iota.
      destruct (ur_stk st3 m3 g1 Hinv3) as [STK3 MI3]. pose proof Hinv3 as (_ & _ & FR3 & _).
      eapply evt_mono; [eapply grd_skip_err with (A := A) (lo := lo);
                        first [exact HAlo | exact FR3 | exact STK3 | exact MI3 | lia]|].
      intros ms4 H4. destruct H4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m4 &
                                     -> & MU4 & WM4 & MI4 & STK4 & _).
      eapply (ur_exit st3 m3 m4 g1 g1 []); [exact Hinv3| | exact WM4| exact MI4| | exact Her3| exact Hrok3| reflexivity|
                                           unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia| exact Hm1|
                                           rewrite (gz_used_ok g1); [lia|]| unfold zlen; cbn; lia| | exact Hf1| lia|
                                           exact Hfc3].
      * eapply munch_weaken; [|exact MU4]. intros x _. exact I.
      * eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf3| | exact MU4| exact WM4|
                             apply Forall_forall; intros iv _; exact I].
        destruct (Her3 g1 eq_refl Hm1) as (_ & _ & E & _). exact E.
      * pose proof Hinv3 as (_ & _ & _ & Hgf4 & _). destruct Hgf4 as [_ Hok4]. exact (proj1 (Hok4 g1 eq_refl)).
      * exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs3| exact MU4| exact WM4| exact I].
Qed.

End Paths.

Theorem gz_read_ok_u :
  gz_read_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof.
Proof using ERR DECOMP Hse Hsd rd_frame zri_keeps SKIPC FETCHC CLAWS zri_frame zrd_frame law_below law_img LAWS Halign Hss Hsf Hs96 skip_stack gunr_munr gbind_mbind gret_mret.
  unfold gz_read_stmt, gz_contract, call_contract. intros g file Bf len Hlen Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hlive & Ha1 & Ha2 & HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  subst a1 a2. laws.
  change (wz (gzio_pc_u FGz_read)) with (wz GZ_RD).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal.
  pose proof (client_stack_u c s m _ sp tp lo Bf len Henv Hcl) as HBfs.
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: 0 at once *)
    rewrite E0. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. apply ur_implM_gret.
    pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
    eapply evt_mono; [eapply grd_len0 with (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|].
    split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [reflexivity|]. split.
    + unfold rd_after. split; [|exact (conj Her Hrok)].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]. split; [exact Hmode| split; [lia|]].
      split; [unfold zlen; cbn; lia|].
      split; [exists []; split; [reflexivity| apply ur_u8arr_nil; lia]| split; [reflexivity| lia]].
  - apply ur_model_read; [exact Hl0|].
    eapply (ur_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact HAlo | exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAal | exact Hnz |
             exact HBf0 | exact HBf63 | exact HBfs | exact Hf0 | exact Her | exact Hmode | exact Hrok | exact Hcl |
             exact Hbl | exact Hbs | exact Hroom | exact (Hroom g eq_refl) | exact Hfc | lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_read with x.have = 0 (gzgetc's call): nothing copied                   *)
(* ------------------------------------------------------------------------- *)

(** gz_fetch and gz_skip (from [x.have = 0]) keep [x.have] at 0, so the copy loop never reaches its copy arm: no byte
    is copied and the caller's buffer is not touched. *)
Hypothesis SKIPH :
  gz_skip_have0_stmt_u gops gfuel skip_stack addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.

Section Paths0.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_read.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HAal : A mod 16 = 0.
Hypothesis Hlen0 : 0 < len0 < 2 ^ 31.

Local Notation Q0 := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                        [] [] (fun r : G * list Z => own (Some (fst r)))
                        (fun r s' m' a0' => a0' = wz 0 /\ snd r = []
                           /\ rd_after usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A
                                (Some (fst r)) s' m'
                           /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g0 /\ g_fd (fst r) = g_fd g0
                           /\ x_pos (g_x g0) <= x_pos (g_x (fst r)))).

Lemma ur0_sp' : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp - 80.
Proof using HA0 Hsp63 Hlo0 HlenE A lo Hs96 stack_of. rewrite unsigned_lit; lia. Qed.

Lemma ur0_sp_mod : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0.
Proof using HA0 Hsp63 Hlo0 HspE HlenE A lo Hs96 stack_of.
  rewrite ur0_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 80) 5 16) by lia.
  replace (bv_unsigned sp - 80 + 5 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** At the loop and calls: [ur_inv] with no client footprint and no buffer, [x.have = 0]. *)
Definition ur0_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) sp tp lo /\ frame c sE st mE m sp []
  /\ grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ x_have (g_x g) = 0.

Lemma ur0_stk : forall st m g, ur0_inv st m g -> stk usegs m lo (bv_unsigned sp + -80) /\ mem_inv usegs m.
Proof using HA0 Hlo0 HlenE LAWS client Hs96 stack_of.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S.
    destruct (stk_split usegs m lo (bv_unsigned sp + -80) (bv_unsigned sp) S ltac:(lia)) as [S1 _]. exact S1.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

Lemma ur0_call_env : forall st m g, ur0_inv st m g -> env c st m (own (Some g)) (wz (bv_unsigned sp + -80)) tp lo.
Proof using HA0 Hsp63 Hlo0 HlenE LAWS client Hs96 stack_of.
  intros st m g Hinv. destruct (ur0_stk st m g Hinv) as [_ MI]. destruct Hinv as (Henv & _). laws.
  eapply Lpush; [exact Henv| rewrite ur0_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
Qed.

Lemma ur0_munch_own : forall m m' g, A = addr (g_self g) ->
  munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' ->
  munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m'.
Proof using HA0 Hlo0 HspE HlenE Hs96 stack_of.
  intros m m' g Hfile MU. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [H1 [H2 _]]. rewrite <- Hfile in H2.
  unfold GZ_STATE_SIZE in H2. split; [lia| split; [lia| exact I]].
Qed.

Lemma ur0_local : forall st m m' g g', ur0_inv st m g ->
  munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> x_have (g_x g') = 0 -> ur0_inv st m' g'.
Proof using HA0 Hlo0 HspE HlenE LAWS client Hs96 stack_of.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _) MU WM MI FR Hgf' Her' Hm' Hrok' Eo Hh'. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Henv (ur0_munch_own m m' g Hfile MU) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hh'))))))).
  rewrite Eo. exact Henv1.
Qed.

Lemma ur0_call_ret : forall st st' m m' g g',
  ur0_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -80)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -80)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  x_have (g_x g') = 0 -> ur0_inv st' m' g'.
Proof using HA0 Hsp63 Hlo0 HlenE HenvE g0 LAWS client Hs96 stack_of.
  intros st st' m m' g g' (Henv & Hfr & [j FR] & _) Hfr' Henv' Hgf' Her' Hm' Hrok' Hh'. laws.
  assert (FR' : rw_cells usegs m' (bv_unsigned sp + -80)
                  [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr'| rewrite ur0_sp'; lia| exact I]. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv') as STK'. rewrite ur0_sp' in STK'.
  replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in STK' by lia.
  pose proof (pf_frame_stk m' lo (bv_unsigned sp) 80 _ STK' FR' eq_refl ltac:(lia)) as STKt.
  pose proof (Lpop c st' m' _ sp (wz (bv_unsigned sp + -80)) tp lo sE mE _ Henv' HenvE ltac:(rewrite ur0_sp'; lia)
                ltac:(rewrite ur0_sp'; exact STKt)) as Henv2.
  refine (conj Henv2 (conj _ (conj (ex_intro _ j FR') (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hh'))))))).
  exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -80)) [] [] Hfr'
                                          ltac:(rewrite ur0_sp'; lia) (fun x H => H))).
Qed.

Lemma ur0_exit : forall st m m' g g' (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ur0_inv st m g -> munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono usegs m m' ->
  mem_inv usegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> rd_ok rd_eof (Some g') st -> own (Some g') = own (Some g) ->
  g_mode g' = GZ_READ -> gz_used g' <= gz_used g0 -> g_fd g' = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g') -> frm0 fc ->
  Q0 (g', []) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)).
Proof using HA0 Hlo0 HspE HlenE LAWS client Hs96 stack_of.
  intros st m m' g g' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hgf' Her' Hrok' Eo Hm' Hused Hfd'
    Hp' Hfc.
  destruct Hinv as (Henv & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Henv (ur0_munch_own m m' g Hfile MU) WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
  split; [|split; [exact Hm'| split; [exact Hused| split; [exact Hfd'| exact Hp']]]].
  unfold rd_after. exact (conj Hgf' (conj Her' Hrok')).
Qed.

Lemma ur0_rel : forall st m g, ur0_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ s_ain (g_strm g) = 0 /\ skip = g_skip g.
Proof using.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|]. split; [exact Eain| exact Hsk].
Qed.


Lemma ur0_zs_out : forall (m : mem) S ni ai ti no ao to p1 p2,
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof using.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply GzContractsRs.rw_cells_app_rs in H. destruct H as [_ H]. apply GzContractsRs.rw_cells_app_rs in H.
  destruct H as [H _]. exact H.
Qed.


Lemma ur0_err : forall (g : G) (st : St) (m : mem)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  ur0_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> frm0 fc ->
  (forall (g' : G) (st1 : St) (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     ur0_inv st1 m1 g' -> frm0 fc1 -> err_result g Z_BUF_ERROR g' ->
     K g' st1 (MS (mkR (wz 0x18aa8) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4
                       a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F1 (wz 0x18aa8) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz 0x18aa8) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz A) (wz (-5))
             (wz 0x102b0) a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof using ERR Hse rd_frame zri_keeps HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE g0 client LAWS Hs96 stack_of law_below.
  intros g st m s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K Hinv Ehow0 Heof1 Hfc KK. laws.
  pose proof Hinv as (Henv0 & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh00).
  pose proof (ur0_call_env st m g Hinv) as Henv.
  destruct (ur0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  assert (Hs : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow0 in E. unfold GZIP, LOOK in E. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof Hfields as (F1 & F2 & _).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (F1 Hs) as (pi & Epi & Einp). destruct (F2 Hol) as (po & Epo & Eoutp).
  destruct (Hz1 Hs) as (i & Ezi).
  pose proof Hmem as (_ & _ & _ & Hpath & _).
  pose proof (UngErr.gz_fp_rlive addr dblocks iblocks g pi po i Hs Epi Epo Ezi) as Efp.
  assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                       (fp_of addr (UngErr.rerr_rest iblocks g pi po i))).
  { pose proof Hdisj as D. rewrite Efp in D. cbn [ivs_disjoint] in D. destruct D as [D _].
    rewrite Forall_forall in D |- *. intros iv Hiv.
    unfold UngErr.rerr_rest, fp_of in Hiv. rewrite map_app in Hiv. cbn [map app fst snd] in Hiv.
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
  pose proof (Lperm _ _ _ _ _ _ _ _ (UngErr.rerr_perm dblocks iblocks g pi po i Hs Epi Epo Ezi) Henv) as Henv'.
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) 0x102b0 (UngErr.rerr_rest iblocks g pi po i)
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(lia) ltac:(lia) Hplen
                ltac:(unfold UngErr.rerr_rest; cbn [app]; right; right; left; reflexivity) HOr Hmok Hmr) as EC.
  cbv zeta in EC. rewrite <- Hfile in EC. unfold call_contract in EC.
  destruct (UPDecomp.ud_lit_eof m MI) as (Lc & Lro & Lsl).
  change UPDecomp.UGDC_MSG_EOF with 0x102b0 in Lc, Lro, Lsl.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite ur0_sp'; lia| exact ur0_sp_mod| exact Hfc].
    cbv beta iota. split; [exact Hhead|]. split; [exact (conj (proj1 Hpath) Hpc)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  rewrite ret_pc_even by lia.
  pose proof Herr' as Herr0.
  pose proof Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (Permutation_sym (UngErr.rerr_perm dblocks iblocks (set_msg msg' (set_err err' (set_have have' g))) pi po i
                                    Hs Epi Epo Ezi)) Henv2) as Henv5.
  assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 A
                    (set_msg msg' (set_err err' (set_have have' g)))).
  { rewrite Hfile in Hzs, Hz, Hk2, GH2, Hmsg2 |- *.
    exact (UPSkip.rerr_rel0 usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zri_keeps m m2 g
             (set_msg msg' (set_err err' (set_have have' g))) Z_BUF_ERROR pi po i nxt inp outp start skip ni no ti to
             how eof past rst ao pad0 pad1 p1 p2 Hs Hm Eain Epi Epo Ezi Hzs Hfields Hmem Hz Hdisj Hrng Hk2
             Herr0 GH2 Hmsg2). }
  assert (Hgf2 : gzh s' m2 A (Some (set_msg msg' (set_err err' (set_have have' g))))).
  { split; [split; [exact Hfile| exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [exact (UngErr.rerr_ok g _ Z_BUF_ERROR Hgok Herr0 ltac:(unfold in_int, Z_BUF_ERROR; lia))| split; lia]. }
  assert (Her2 : gz_er (Some (set_msg msg' (set_err err' (set_have have' g))))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g have' err' msg' (Her g eq_refl) Hm Eerr' (fun _ => conj Heof1 Ehow0) Ehave' Hmo' Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (set_msg msg' (set_err err' (set_have have' g)))) s').
  { intros g1 E Hm1. injection E as <-. eapply rd_frame; [exact Hfr2|]. exact (Hrok g eq_refl Hm). }
  assert (Hh2 : x_have (g_x (set_msg msg' (set_err err' (set_have have' g)))) = 0).
  { change (have' = 0). destruct Ehave' as [E|E]; [exact E| rewrite E; exact Hh00]. }
  pose proof (ur0_call_ret st s' m m2 g _ Hinv Hfr2 Henv5 Hgf2 Her2 Hm Hrok2 Hh2) as Hinv2.
  eapply KK; [exact Hinv2| exact Hfc2| exact Herr0].
Qed.


Lemma ur0_dec : forall (g : G) (st : St) (m : mem) (Bo k : Z)
    (s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G * list Z * Z -> St -> machine_state -> Prop),
  ur0_inv st m g -> g_how g = GZIP -> x_have (g_x g) = 0 -> s_aout (g_strm g) = k -> 0 <= k < 2 ^ 31 ->
  0 <= Bo < 2 ^ 63 -> rw_cells usegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz k)] -> frm0 fc ->
  (forall (g1 : G) (r : Z) (st1 : St) (m1 : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F1 : bvmap 5 word) (fc1 : bv 32),
     ur0_inv st1 m1 g1 -> frm0 fc1 -> same_pos g g1 -> (r = 0 \/ r = -1) -> (r = 0 -> g_eof g1 = 1) ->
     K (g1, [], r) st1
       (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz r) a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz PC_GRD_MDEC) fc1 None m1 (seg_rom usegs))) ->
  implM usegs (gz_decomp gops gfuel g true) st K
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) s1v (wz A) a1 a2 a3 a4 a5 a6 a7
             s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GRD_DECOMP) fc None m (seg_rom usegs)).
Proof using DECOMP HA0 Hlo0 HspE HlenE HenvE Hsp63 g0 Hsd Hs96 LAWS client zri_frame zrd_frame law_below stack_of.
  intros g st m Bo k s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Hhv0 Eao Hk HBo Hc Hfc KK.
  pose proof INV as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok & Hh00).
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile _] _].
  pose proof (DECOMP g A Bo true Ehow Hhv0 ltac:(lia) HBo) as DC. unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GRD_DECOMP) with (wz (gzio_pc_u FGz_decomp)).
    eapply DC; [exact (ur0_call_env st m g INV)| | rewrite ur0_sp'; lia| exact ur0_sp_mod| exact Hfc].
    cbv beta. split; [unfold rd_live; exact (conj (conj Hgz0 eq_refl) (conj Hm (conj Her Hrok)))|].
    rewrite Eao. exact Hc. }
  intros [[g1 got] r] st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as [[(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]] [Heof1 Hgot]].
  cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1, Heof1, Hgot.
  rewrite ret_pc_even by (unfold PC_GRD_MDEC; lia).
  assert (Hh1 : x_have (g_x g1) = 0) by (destruct Hpos1 as (_ & _ & _ & P4 & _); first [rewrite <- P4; exact Hhv0 | rewrite P4; exact Hhv0 | lia]).
  pose proof (ur0_call_ret st st2 m m2 g g1 INV Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1 Hh1) as Hinv2.
  subst got c0. rewrite pa_gzw_wz.
  eapply KK; [exact Hinv2| exact Hfc2| exact Hpos1| exact Hr| exact Heof1].
Qed.


Lemma ur0_munch_own2 : forall m m' g, A = addr (g_self g) ->
  munch [(A, A + 184); (bv_unsigned sp - 80, bv_unsigned sp)] m m' ->
  munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m'.
Proof using HA0 Hlo0 HspE HlenE Hs96 stack_of.
  intros m m' g Hfile MU. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [H1 [H2 _]]. rewrite <- Hfile in H2.
  unfold GZ_STATE_SIZE in H2. split; [lia| split; [lia| exact I]].
Qed.

Lemma ur0_local2 : forall st m m' g g', ur0_inv st m g ->
  munch [(A, A + 184); (bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  grd_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> x_have (g_x g') = 0 -> ur0_inv st m' g'.
Proof using HA0 Hlo0 HspE HlenE LAWS client Hs96 stack_of.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _) MU WM MI FR Hgf' Her' Hm' Hrok' Eo Hh'. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ sp tp lo Henv (ur0_munch_own2 m m' g Hfile MU) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hh'))))))).
  rewrite Eo. exact Henv1.
Qed.

(** The exit with [lft] left and nothing copied. *)
Lemma ur0_exit_at : forall (g : G) (st : St) (m : mem) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ur0_inv st m g -> 0 <= lft < 2 ^ 31 ->
  gz_used g <= gz_used g0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  evt usegs (Q0 (pr_fin (g, [], lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz 0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz lft) (wz Bf) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_EXIT) fc None m (seg_rom usegs)).
Proof using HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE zri_frame zrd_frame law_below LAWS client Hs96 stack_of.
  intros g st m lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 F fc Hinv Hl Hused Hseek Hfd Hp0 Hfc.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh0).
  destruct (ur0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & _ & Eef & _). subst eof.
  unfold pr_fin. cbn [fst snd].
  destruct (Z.eq_dec lft 0) as [L0|L0]; [|destruct (Z.eq_dec (g_eof g) 0) as [E0|E0]].
  1, 2: replace (negb (lft =? 0) && negb (g_eof g =? 0)) with false
          by (first [rewrite L0; reflexivity| rewrite E0; destruct (lft =? 0); reflexivity]); cbv iota;
        eapply evt_mono;
        [eapply grd_exit_noeof with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := 0);
           first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia | (left; lia) | (right; lia)]|];
        intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 &
                    STK2 & GH2);
        (eapply (ur0_exit st m m2 g g); [exact Hinv| eapply munch_weaken; [|exact MU2]; intros x _; exact I| exact WM2|
                                         exact MI2| | exact Her| exact Hrok| reflexivity|
                                         exact Hm| exact Hused| exact Hfd| exact Hp0| exact Hfc]);
        eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU2| exact WM2|
                             apply Forall_forall; intros iv _; exact I].
  - replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grd_exit_eof with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := 0);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    assert (MU2'' : munch [(A, A + 184)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    eapply (ur0_exit st m m2 g (set_past 1 g)); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                exact (pr_past_er g Her)|
                                                exact (ur_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                exact Hm| exact Hused| exact Hfd| exact Hp0| exact Hfc].
    refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m2 g (set_past 1 g) A nxt nxt inp outp start skip skip ni no no ti to how (g_eof g)
              past 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields Hmem Hz Hdisj Hrng MU2'' WM2
              GH2 _ (pr_past_fields addr g inp outp nxt start skip ni no how (g_eof g) past rst ao Hfields Hm)
              Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
    eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

Lemma ur0_exit_at18 : forall (g : G) (st : St) (m : mem) (lft : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ur0_inv st m g -> 0 < lft < 2 ^ 31 ->
  gz_used g <= gz_used g0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) -> frm0 fc ->
  g_eof g <> 0 ->
  evt usegs (Q0 (pr_fin (g, [], lft)) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz 0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz lft) (wz Bf) x4 x5 x6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x18a44) fc None m (seg_rom usegs)).
Proof using HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE zri_frame zrd_frame law_below LAWS client Hs96 stack_of.
  intros g st m lft ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x4 x5 x6 t3 t4 t5 t6 F fc Hinv Hl Hused Hseek Hfd Hp0 Hfc E0.
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh0).
  destruct (ur0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & Ok11 & _).
  unfold in_int in Ok11.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & _ & Eef & _). subst eof.
  unfold pr_fin. cbn [fst snd].
  assert (L0 : lft <> 0) by lia.
    replace (negb (lft =? 0) && negb (g_eof g =? 0)) with true
      by (rewrite (proj2 (Z.eqb_neq _ _) L0), (proj2 (Z.eqb_neq _ _) E0); reflexivity).
    cbv iota.
    eapply evt_mono.
    { eapply grd_exit_eof18 with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (len := lft) (got := 0);
        first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & STK2 & GH2).
    assert (MU2' : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    assert (MU2'' : munch [(A, A + 184)] m m2).
    { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [lia| exact I]. }
    eapply (ur0_exit st m m2 g (set_past 1 g)); [exact Hinv| exact MU2'| exact WM2| exact MI2| |
                                                exact (pr_past_er g Her)|
                                                exact (ur_rd_same g (set_past 1 g) st Hrok eq_refl eq_refl)| reflexivity|
                                                exact Hm| exact Hused| exact Hfd| exact Hp0| exact Hfc].
    refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame st m m2 g (set_past 1 g) A nxt nxt inp outp start skip skip ni no no ti to how (g_eof g)
              past 1 rst ao ao pad0 pad1 p1 p2 Hfile (pr_past_ok g Hgok) HA' HA63 Hfields Hmem Hz Hdisj Hrng MU2'' WM2
              GH2 _ (pr_past_fields addr g inp outp nxt start skip ni no how (g_eof g) past rst ao Hfields Hm)
              Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    change (s_ain (g_strm (set_past 1 g))) with (s_ain (g_strm g)).
    eapply rw_cells_transport; [exact Hzs| exact MU2| exact WM2|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

(** The copy loop at [x.have = 0]. *)
Lemma ur0_main : forall n (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 <= Bf < 2 ^ 63 -> ur0_inv st m g -> gz_used g <= gz_used g0 -> g_seek g = 0 -> g_fd g = g_fd g0 -> x_pos (g_x g0) <= x_pos (g_x g) ->
  frm0 fc ->
  implM usegs (gz_read_loop gops gfuel n g len0 []) st (fun x s' ms' => evt usegs (Q0 (pr_fin x) s') ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz A) (wz 0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz len0) (wz Bf) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom usegs)).
Proof using ERR DECOMP Hse Hsd rd_frame zri_keeps Hlen0 HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE FETCHC zri_frame zrd_frame law_below LAWS client Hsf Hs96 stack_of gunr_munr gbind_mbind gret_mret.
  induction n as [|n IH]; intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    HBf0 Hinv Hused Hseek Hfd Hp0 Hfc.
  { cbn [gz_read_loop]. apply ur_implM_gunr. }
  pose proof Hinv as (Henv & Hfr & [j FR] & Hgf & Her & Hm & Hrok & Hh0).
  destruct (ur0_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (Ehow & _ & Eain & _ & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _).
  unfold in_int in Ok11, Ok9. unfold POS_MAX in Ok3.
  pose proof Hfields as (_ & _ & _ & Frd & _). destruct (Frd Hm) as (_ & Ehw & Eef & _).
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HWfr : Forall (fun iv => disjoint_from [(bv_unsigned sp - 80, bv_unsigned sp)] (fst iv) (snd iv - fst iv))
                        (gz_fp addr dblocks iblocks g)).
  { eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  laws.
  (* n stored at sp + 12, then the test of eof *)
  eapply implM_evt.
  { eapply grm_to_zero with (A := A) (lo := lo) (have := x_have (g_x g));
      first [exact HAlo | exact (ex_intro _ j FR) | exact STK | exact Hhead | exact MI | lia]. }
  intros ms1 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & FR1 & STK1 & GH1 &
              MU1 & WM1 & MI1).
  assert (MU1w : munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ [Hx _]].
    split; [exact Hx| exact I]. }
  assert (Hgf1 : gzh st m1 A (Some g)).
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact HWfr]. }
  pose proof (ur0_local st m m1 g g Hinv MU1w WM1 MI1 FR1 Hgf1 Her Hm Hrok eq_refl Hh0) as Hinv1.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  - assert (HWF : (g_how g = LOOK \/ len0 < g_size g * 2) \/ (g_how g = GZIP /\ g_size g * 2 <= len0)).
    { destruct Ehow as [E|(E & _ & _)]; [left; left; exact E|].
      destruct (Z_lt_le_dec len0 (g_size g * 2)); [left; right; lia| right; split; [exact E| lia]]. }
    destruct HWF as [HW|HW].
    + (* gz_fetch, then the loop again *)
      apply ur_read_fetch; [lia| exact Hh0| exact He0| exact HW|].
      eapply implM_evt.
      { eapply grm_to_fetch with (A := A) (eof := eof) (how := how) (have := x_have (g_x g));
          first [exact GH1 | lia | (unfold LOOK, GZIP in *; lia)]. }
      intros ms2 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc_u FGz_fetch)).
        eapply FC; [exact (ur0_call_env st m1 g Hinv1)|
                    cbv beta; unfold rd_live; exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite ur0_sp'; lia| exact ur0_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms3 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1.
      assert (Hh1 : x_have (g_x g1) = 0) by (rewrite (same_pos_have g g1 Hpos1); exact Hh0).
      rewrite ret_pc_even by (unfold PC_GRD_MFETCH; lia).
      pose proof (ur0_call_ret st st2 m1 m2 g g1 Hinv1 Hfr2 Henv2 Hgf2 Her1 Hm1 Hrok1 Hh1) as Hinv2.
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct Hr as [Er|Er]; subst r1.
      * replace (0 =? -1) with false by reflexivity. cbv iota.
        eapply implM_evt; [eapply grm_fetch_ok; lia|]. intros ms4 ->.
        eapply IH; [exact HBf0| exact Hinv2| rewrite (same_pos_used g g1 Hpos1); exact Hused|
                    rewrite (proj1 (proj2 Hpos1)); exact Hseek| rewrite (same_pos_fd g g1 Hpos1); exact Hfd|
                    rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
      * replace (-1 =? -1) with true by reflexivity.
        pose proof Hinv2 as (_ & _ & _ & Hgf3 & _).
        destruct Hgf3 as [[_ Hrel3] Hok3].
        destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 &
                           ao3 & q0 & q1 & q2 & q3 & Hhead3 & _).
        replace (true && (x_have (g_x g1) =? 0)) with true by (rewrite Hh1; reflexivity). cbv iota.
        pose proof Hhead3 as GH3. rewrite Hh1 in GH3.
        eapply evt_mono; [eapply grm_fetch_err with (A := A); first [exact GH3 | lia]|].
        intros ms4 (d0 & d1 & d2 & d3 & ->).
        eapply (ur0_exit_at g1 st2 m2 len0); [exact Hinv2| lia| rewrite (same_pos_used g g1 Hpos1); exact Hused|
                 rewrite (proj1 (proj2 Hpos1)); exact Hseek|
                 rewrite (same_pos_fd g g1 Hpos1); exact Hfd| rewrite (proj1 Hpos1); exact Hp0| exact Hfc2].
    + (* GZIP, 2 size <= len: gz_decomp, nothing produced *)
      destruct HW as [Egz Hsz2].
      apply ur_read_gzip; [lia| exact Hh0| exact He0| rewrite Egz; unfold GZIP, LOOK; lia|
                           rewrite Egz; unfold GZIP, COPY; lia| lia|].
      assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
      { rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size.
        cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *. split; [lia| exact I]. }
      assert (Hmem1 : gz_mem usegs addr dblocks iblocks m1 g inp outp ni).
      { eapply gzm_away; [exact Hfields| exact Hmem| exact Eain| exact MU1| exact WM1| exact HWfr]. }
      assert (Hz1 : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m1 (A + GZ_OFF_STRM) g ti to).
      { rewrite Hfile in Hz |- *.
        eapply gzz_away; [exact zrd_frame| exact zri_frame| exact Hz| exact MU1| exact WM1| exact HWfr]. }
      eapply implM_evt.
      { eapply grm_to_gzip with (A := A) (lo := lo) (len := len0) (buf := Bf) (got := 0);
          first [exact HAlo | exact GH1 | exact ZS1 | exact MI1 | (rewrite Egz in Ehw; unfold GZIP in Ehw; lia) | lia]. }
      intros ms2 (b1' & b2' & b3' & m2 & -> & GH2 & ZP2 & MU2 & WM2 & MI2).
      assert (MU2' : munch [(A, A + 184)] m1 m2).
      { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [lia| exact I]. }
      assert (MU2'' : munch [(A, A + 184); (bv_unsigned sp - 80, bv_unsigned sp)] m1 m2).
      { eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [lia| exact I]. }
      assert (FR2 : grd_frame m2 sp ra s0 s1 s2 s3 s4 s5 s6).
      { destruct FR1 as [j1 FR1]. exists j1. eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2|].
        cbn [disjoint_from cells_size csize Nat.add]. split; [|exact I]. unfold GZ_STATE_SIZE in HAlo. lia. }
      set (ga := set_aout len0 g).
      assert (Hgfa : gzh st m2 A (Some ga)).
      { refine (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                  st m1 m2 g ga A nxt nxt inp outp start skip skip ni no Bf ti to how
                  eof past past rst ao len0 pad0 pad1 p1 p2 Hfile
                  (pr_aout_ok g len0 Hgok Hm ltac:(lia)) HA0 HA63 Hfields Hmem1 Hz1 Hdisj Hrng MU2' WM2 _ _
                  (pr_aout_fields addr g len0 inp outp nxt start skip ni no how eof
                     past rst ao Bf len0 Hfields Hm)
                  Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
        - unfold ga. cbn [set_aout set_strm g_x x_have x_pos g_mode g_fd g_path g_size g_want g_direct g_seek g_err
                          g_self g_msg g_level g_strategy].
          exact GH2.
        - change (s_ain (g_strm ga)) with (s_ain (g_strm g)). rewrite Eain. exact ZP2. }
      pose proof (ur0_local2 st m1 m2 g ga Hinv1 MU2'' WM2 MI2 FR2 Hgfa (pr_aout_er g _ Her) Hm
                    (ur_rd_same g ga st Hrok eq_refl eq_refl) eq_refl Hh0) as Hinva.
      eapply (ur0_dec ga st m2 Bf len0); [exact Hinva| exact Egz| exact Hh0| reflexivity| lia|
                                         lia| exact (ur0_zs_out m2 _ _ _ _ _ _ _ _ _ ZP2)| exact Hfc|].
      intros g1 r st1 m3 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv3 Hfc1 Hpos1 Hr Heof1.
      destruct Hpos1 as (P1 & P2 & P3 & P4 & P5). unfold ga in P1, P2, P3, P4, P5.
      cbn [set_aout set_strm g_x x_have x_pos g_seek g_skip g_fd] in P1, P2, P3, P4, P5.
      rewrite Hh0 in P4. cbv beta. cbn [fst snd].
      rewrite (pr_dec0 g1 P4). rewrite P4. rewrite ?Z.sub_0_r, ?app_nil_r.
      cbn [zlen length Z.of_nat app] in *. rewrite ?Z.sub_0_r, ?Z.add_0_r.
      pose proof Hinv3 as (_ & _ & FR3 & _ & Her3 & Hm3 & Hrok3 & Hh3).
      destruct (ur0_stk st1 m3 g1 Hinv3) as [STK3 MI3].
      destruct (ur0_rel st1 m3 g1 Hinv3) as (nxt3 & inp3 & outp3 & skip3 & ni3 & no3 & ti3 & to3 & rst3 & ao3 & q0 & q1 &
        r1' & r2' & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3 & Hfile3 & Hgok3 & HA633 & Eain3 & Esk3).
      assert (GHd : rw_cells usegs m3 A
                (gz_head 0 nxt3 (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                         inp3 outp3 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1) (g_level g1)
                         (g_strategy g1) rst3 skip3 (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 q0) q1))
        by (rewrite <- Hh3; exact Hhead3).
      pose proof Hinv3 as (Henv3 & _).
      pose proof (law_below _ _ _ _ _ _ _ Henv3) as Hbelow3.
      change (fp_of addr (own (Some g1))) with (gz_fp addr dblocks iblocks g1) in Hbelow3.
      assert (HWfr3 : Forall (fun iv => disjoint_from [(bv_unsigned sp - 80, bv_unsigned sp)] (fst iv) (snd iv - fst iv))
                            (gz_fp addr dblocks iblocks g1)).
      { eapply Forall_impl; [|exact Hbelow3]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I]. }
      assert (KEY : forall m4, munch [(A, A + 136); (bv_unsigned sp - 80, bv_unsigned sp)] m3 m4 -> wmono usegs m3 m4 ->
                mem_inv usegs m4 -> grd_frame m4 sp ra s0 s1 s2 s3 s4 s5 s6 ->
                rw_cells usegs m4 A
                  (gz_head 0 nxt3 (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1))) (g_size g1) (g_want g1)
                     inp3 outp3 (g_direct g1) (g_how g1) (g_start g1) (g_eof g1) (g_past g1) (g_level g1)
                     (g_strategy g1) rst3 skip3 (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 q0) q1) ->
                ur0_inv st1 m4 g1).
      { intros m4 MU4 WM4 MI4 FR4 GH4.
        destruct (ur_mid sp A m3 m4 A (A + 136) (bv_unsigned sp - 80) (bv_unsigned sp) MU4 WM4) as (mm & MUa & WMa & MUb & WMb).
        assert (Hmemm : gz_mem usegs addr dblocks iblocks mm g1 inp3 outp3 ni3).
        { eapply gzm_away; [exact Hfields3| exact Hmem3| exact Eain3| exact MUa| exact WMa| exact HWfr3]. }
        assert (Hzm : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout mm (A + GZ_OFF_STRM) g1 ti3 to3).
        { rewrite Hfile3 in Hz3 |- *.
          eapply gzz_away; [exact zrd_frame| exact zri_frame| exact Hz3| exact MUa| exact WMa| exact HWfr3]. }
        assert (ZS4 : rw_cells usegs m4 (A + GZ_OFF_STRM) (zs_head ni3 (s_ain (g_strm g1)) ti3 no3 ao3 to3 r1' r2')).
        { rewrite Eain3. eapply rw_cells_transport; [exact Hzs3| exact MU4| exact WM4|].
          rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *.
          split; [lia| split; [lia| exact I]]. }
        assert (Hgf4 : gzh st1 m4 A (Some g1)).
        { eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                    st1 mm m4 g1 g1 A); try reflexivity;
            first [exact Hfile3| exact Hgok3| exact HA633| exact Hfields3| exact Hmemm| exact Hzm| exact Hdisj3|
                   exact Hrng3| exact WMb| exact ZS4| exact Eain3| lia| idtac].
          - eapply munch_weaken; [|exact MUb]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
            split; [lia| exact I].
          - rewrite Hh3. exact GH4. }
        exact (ur0_local st1 m3 m4 g1 g1 Hinv3 MU4 WM4 MI4 FR4 Hgf4 Her3 Hm3 Hrok3 eq_refl Hh3). }
      destruct Hr as [-> | ->].
      * replace ((len0 =? 0) || (0 =? -1)) with false
          by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia). cbv iota.
        apply ur_implM_of_evt. eapply evt_mono;
          [eapply grm_dec_more0 with (A:=A) (lo:=lo) (k:=0) (len:=len0) (buf:=Bf) (got:=0);
           first [exact HAlo|exact FR3|exact STK3|exact GHd|exact MI3|lia]|].
        intros ms4 (ra4&y0&y1&y2&e0&e1&e2&e3&e4&e5&e6&e7&y3&y4&y5&y6&m4&->&FR4&STK4&GH4&MU4&WM4&MI4).
        rewrite ?Z.sub_0_r, ?Z.add_0_r in *.
        pose proof (KEY m4 MU4 WM4 MI4 FR4 GH4) as Hinv4.
        eapply IH; [exact HBf0| exact Hinv4| | rewrite P2; exact Hseek| rewrite P5; exact Hfd| rewrite P1; exact Hp0| exact Hfc1].
        rewrite (ur_used0 g1) by (rewrite P2; exact Hseek). rewrite (ur_used0 g Hseek) in Hused.
        first [rewrite P1; exact Hused | rewrite <- P1; exact Hused | lia].
      * replace ((len0 =? 0) || (-1 =? -1)) with true by (symmetry; apply orb_true_iff; right; reflexivity).
        cbv iota.
        eapply evt_mono;
          [eapply grm_dec_stop0 with (A:=A) (lo:=lo) (k:=0) (r:=-1) (len:=len0) (buf:=Bf) (got:=0);
           first [exact HAlo|exact FR3|exact STK3|exact GHd|exact MI3|lia]|].
        intros ms4 (e0&e1&e2&e3&e4&e5&m4&->&FR4&STK4&GH4&MU4&WM4&MI4).
        rewrite ?Z.sub_0_r, ?Z.add_0_r in *.
        pose proof (KEY m4 MU4 WM4 MI4 FR4 GH4) as Hinv4.
        eapply (ur0_exit_at g1 st1 m4 len0); [exact Hinv4| lia| | rewrite P2; exact Hseek| rewrite P5; exact Hfd|
                                             rewrite P1; exact Hp0| exact Hfc1].
        rewrite (ur_used0 g1) by (rewrite P2; exact Hseek). rewrite (ur_used0 g Hseek) in Hused.
        first [rewrite P1; exact Hused | rewrite <- P1; exact Hused | lia].
  - (* at the end of the input *)
    apply ur_read_end; [exact Hh0| exact He| exact Eain|].
    assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
    { rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size.
      cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB in *. split; [lia| exact I]. }
    destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
    2: { apply ur_implM_gret. apply evt_done.
         assert (Hne : g_how g <> 2 \/ g_err g <> 0).
         { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
         eapply evt_mono.
         { eapply grm_eof_skip with (A := A) (lo := lo) (have := x_have (g_x g)).
           all: try exact GH1. all: try exact ZS1. all: try exact HAlo. all: try exact 0. all: try lia.
           all: try (assert (Hie : in_int (g_err g)) by (unfold gz_ok in Hgok; tauto); unfold in_int in Hie; lia).
           all: try (unfold GZIP, Z_OK in *; lia). }
         intros ms5 (ue0 & ue1 & ->).
         eapply (ur0_exit_at18 g st m1 len0); [exact Hinv1| lia| exact Hused| exact Hseek| exact Hfd| exact Hp0| exact Hfc|
                                              exact He]. }
    apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
    assert (Heof1 : g_eof g = 1).
    { first [lia | (pose proof Hgok as Hgk; unfold gz_ok in Hgk; lia) | (destruct (Her g eq_refl Hm) as (_ & _ & _ & HE1 & _); first [apply HE1; lia | lia])]. }
    eapply implM_evt.
    { eapply grm_eof_err with (A := A) (lo := lo) (have := x_have (g_x g)).
      all: try exact GH1. all: try exact ZS1. all: try exact HAlo. all: try lia.
      all: try (unfold GZIP, Z_OK in *; lia). }
    intros ms2 (q3 & ->).
    change (wz 0x17c8c) with (wz GZ_ERROR_FN).
    eapply (ur0_err g st m1); [exact Hinv1| exact Ege1| exact Heof1| exact Hfc|].
    intros g' st1 m2 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv2 Hfc1 Herr0.
    apply evt_done.
    pose proof Herr0 as (h' & e' & mg' & Eg' & _ & _). subst g'.
    eapply evt_cut; [apply grm_err_ret|]. intros ms3 ->.
    eapply (ur0_exit_at18 _ st1 m2 len0); [exact Hinv2| lia| exact Hused| exact Hseek| exact Hfd| exact Hp0| exact Hfc1| ].
    cbn [g_eof set_msg set_err set_have set_x]. lia.
Qed.

(** gz_read's entry with [len0 <> 0] and [x.have = 0]. *)
Lemma ur0_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh sE mE A (Some g0) -> gz_er (Some g0) -> g_mode g0 = GZ_READ -> rd_ok rd_eof (Some g0) sE ->
  x_have (g_x g0) = 0 -> frm0 fc -> 0 <= Bf < 2 ^ 63 ->
  implM usegs (gz_skip_pending gops gfuel g0) sE
    (fun r s' ms' => if snd r =? -1 then evt usegs (Q0 (fst r, []) s') ms'
                     else implM usegs (gz_read_loop gops gfuel gfuel (fst r) len0 []) s'
                            (fun x s'' ms'' => evt usegs (Q0 (pr_fin x) s'') ms'') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_RD) fc None mE (seg_rom usegs)).
Proof using ERR DECOMP Hse Hsd rd_frame zri_keeps Hlen0 HAal HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE SKIPH FETCHC zri_frame zrd_frame law_below LAWS client Hss Hsf Hs96 skip_stack stack_of gunr_munr gbind_mbind gret_mret.
  intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgf Her Hm Hrok Hh0 Hfc HBf0. laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g0 eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g0 eq_refl Hm) as (_ & _ & Eain & _).
  pose proof Hgok as (_ & _ & Ok3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & Ok17 & _).
  unfold in_int in Ok17. unfold POS_MAX in Ok3, Ok16.
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  assert (Hpush : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono usegs mE m1 -> mem_inv usegs m1 ->
            grd_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 -> ur0_inv sE m1 g0).
  { intros m1 MU WM MI1 FR1.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c sE mE m1 _ sp tp lo HenvE MU' WM MI1) as [Henv1 Hfr1].
    refine (conj Henv1 (conj Hfr1 (conj FR1 (conj _ (conj Her (conj Hm (conj Hrok Hh0))))))).
    eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  pose proof Hfields as (_ & _ & _ & _ & _ & Esk & _).
  destruct (Z.eq_dec (g_skip g0) 0) as [Ek0|Ek].
  - (* no skip pending: the copy loop *)
    assert (Es0 : g_seek g0 = 0) by (first [rewrite Ok17, Ek0; reflexivity | lia]).
    unfold gz_skip_pending. rewrite Ek0. cbn [negb Z.eqb].
    apply ur_implM_gret. cbv beta. cbn [fst snd]. replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof Hhead as GH0. rewrite Es0 in GH0.
    eapply evt_mono.
    { eapply grd_noseek with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact HAal | exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 H1.
    destruct H1 as (ra1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                    -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    pose proof (Hpush m1 MU1 WM1 MI1 FR1) as Hinv1.
    eapply (ur0_main gfuel g0 sE m1); [exact HBf0| exact Hinv1| lia| exact Es0| reflexivity| lia| exact Hfc].
  - (* a skip pending: gz_skip(state) *)
    unfold gz_skip_pending.
    replace (negb (g_skip g0 =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Ek); reflexivity). cbv iota.
    apply ur_implM_of_evt.
    eapply evt_cut.
    { eapply grd_seek_pre with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact HAal | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    pose proof (Hpush m1 MU1 WM1 MI1 FR1) as Hinv1.
    eapply evt_cut.
    { eapply grd_seek_skip with (A := A) (lo := lo) (have := x_have (g_x g0)) (nxt := nxt) (len := len0) (buf := Bf);
        first [exact HAlo | exact FR1 | exact STK1 | exact GH1 | exact MI1 | lia]. }
    intros ms2 (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m2 &
                -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2 & ->).
    apply evt_done.
    pose proof (SKIPH g0 A ltac:(lia) Hh0) as SK.
    unfold call_contract in SK.
    pose proof Hinv1 as (_ & _ & _ & Hgf1 & _).
    eapply implM_mono.
    { eapply SK; [exact (ur0_call_env sE m1 g0 Hinv1)| | rewrite ur0_sp'; lia| exact ur0_sp_mod| exact Hfc].
      cbv beta. unfold rd_live, at_file.
      exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok))). }
    intros [g1 rr] st3 ms3 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 &
                       -> & Hfc3 & Henv3 & Hfr3 & Hk3 & Hres).
    destruct Hres as [(Ec0 & Hr & Hm1 & Hgf3 & Her3 & Hrok3) (Hp1 & Hf1 & Hk1 & Hh1 & Hps1)].
    cbn [fst snd] in Ec0, Hr, Hm1, Hgf3, Her3, Hrok3, Hp1, Hk1, Hf1, Hh1, Hps1.
    rewrite ret_pc_even by (unfold PC_GRD_SKIPRET; lia).
    pose proof (ur0_call_ret sE st3 m1 m3 g0 g1 Hinv1 Hfr3 Henv3 Hgf3 Her3 Hm1 Hrok3 Hh1) as Hinv3.
    pose proof (gz_used_ok g0 Hgok) as Hused0.
    subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
    destruct Hr as [Er|Er]; subst rr.
    + replace (0 =? -1) with false by reflexivity. cbv iota.
      specialize (Hk1 eq_refl).
      pose proof Hinv3 as (_ & _ & _ & Hgf4 & _). destruct Hgf4 as [_ Hok4]. destruct (Hok4 g1 eq_refl) as [Hgok4 _].
      pose proof Hgok4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok417 & _).
      assert (Hs1 : g_seek g1 = 0) by (first [rewrite Ok417, Hk1; reflexivity | lia]).
      eapply implM_evt.
      { eapply grd_skip_ok. all: exact (wz 0). }
      cbv beta.
      intros ms4 Hms4. destruct Hms4 as [a1' Hms4]. subst ms4.
      eapply (ur0_main gfuel g1 st3 m3); [exact HBf0| exact Hinv3| rewrite (ur_used0 g1 Hs1); lia| exact Hs1| exact Hf1| lia|
                                         exact Hfc3].
    + replace (-1 =? -1) with true by reflexivity. cbv iota.
      destruct (ur0_stk st3 m3 g1 Hinv3) as [STK3 MI3]. pose proof Hinv3 as (_ & _ & FR3 & _).
      eapply evt_mono; [eapply grd_skip_err with (A := A) (lo := lo);
                        first [exact HAlo | exact FR3 | exact STK3 | exact MI3 | lia]|].
      intros ms4 H4. destruct H4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m4 &
                                     -> & MU4 & WM4 & MI4 & STK4 & _).
      eapply (ur0_exit st3 m3 m4 g1 g1); [exact Hinv3| | exact WM4| exact MI4| | exact Her3| exact Hrok3| reflexivity|
                                         exact Hm1| | exact Hf1| lia| exact Hfc3].
      * eapply munch_weaken; [|exact MU4]. intros x _. exact I.
      * eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf3| | exact MU4| exact WM4|
                             apply Forall_forall; intros iv _; exact I].
        destruct (Her3 g1 eq_refl Hm1) as (_ & _ & E & _). exact E.
      * pose proof Hinv3 as (_ & _ & _ & Hgf4 & _). destruct Hgf4 as [_ Hok4].
        rewrite (gz_used_ok g1 (proj1 (Hok4 g1 eq_refl))), Hused0. lia.
Qed.

End Paths0.

Theorem gz_read0_ok_u :
  gz_read0_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof using ERR DECOMP Hse Hsd rd_frame zri_keeps SKIPH FETCHC zri_frame zrd_frame law_below law_img LAWS client Halign Hss Hsf Hs96 skip_stack gunr_munr gbind_mbind gret_mret.
  unfold gz_read0_stmt, gz_contract, call_contract. intros g file Bf len Hlen Hh0 HBf0.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hlive & Ha1 & Ha2).
  destruct Hlive as ([Hf Ha0] & Hmode & Her & Hrok).
  subst a1 a2. laws.
  change (wz (gzio_pc_u FGz_read)) with (wz GZ_RD).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as HAal.
  destruct (Z.eq_dec len 0) as [E0|Hl0].
  - (* len = 0: 0 at once *)
    rewrite E0. unfold gz_read. replace (0 =? 0) with true by reflexivity. cbv iota. apply ur_implM_gret.
    pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
    eapply evt_mono; [eapply grd_len0 with (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split.
    + unfold rd_after. split; [|exact (conj Her Hrok)].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU| exact WM|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I].
    + split; [exact Hmode| split; [lia| split; [reflexivity| lia]]].
  - apply ur_model_read; [exact Hl0|].
    eapply (ur0_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact HAlo | exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAal | exact Hnz |
             exact HBf0 | exact Hf0 | exact Her | exact Hmode | exact Hrok | exact Hh0 | exact Hfc | lia].
Qed.

End ReadU.
