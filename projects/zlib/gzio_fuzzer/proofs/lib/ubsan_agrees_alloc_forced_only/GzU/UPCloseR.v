(* SPDX-License-Identifier: MIT *)
(** * GzU.UPCloseR — U4, on the UBSan image ([usegs]), ported from GzR.PCloseR — gzclose_r's contract (step c4)

    [GzReadContracts.gzclose_r_stmt] on gzio's image, from the segments of [GzR.RCloseR] and the callees'
    contracts: [GzCallees.free_spec], [GzReadCalls.iend_spec] and [GzReadCalls.close_rd_spec], and
    gz_error's [GzContracts.gz_error_stmt2] (no message when msg = NULL).
    A read handle: inflateEnd, free(out), free(in) (when [size <> 0]), gz_error(state, Z_OK, NULL),
    free(path), close(fd), free(state); the gz layer owns nothing after.  NULL or a write handle:
    Z_STREAM_ERROR, nothing touched. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook RCloseR PAvail PFetch.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGiPcs UReadCalls URCloseR UReadKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pcr_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma pcr_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

Section CloseR.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variables (end_stack close_stack : Z).
Hypothesis Hs64 : 64 <= stack_of FGzclose_r.
Hypothesis Hse : 32 + end_stack <= stack_of FGzclose_r.
Hypothesis Hsf : 32 + cstack_of CFree <= stack_of FGzclose_r.
Hypothesis Hsg : 32 + stack_of FGz_error <= stack_of FGzclose_r.
Hypothesis Hsk : 32 + close_stack <= stack_of FGzclose_r.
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
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis IEND : iend_spec usegs gops end_stack addr zri iblocks env frame.
Hypothesis CLOSE : close_rd_spec usegs gops close_stack addr env frame rd_eof.

(** gz_error with the "no message when msg = NULL" conjunct ([GzContracts.gz_error_stmt2]). *)
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pcr_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pcr_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(** gzclose_r's result: Z_ERRNO if close failed, else Z_BUF_ERROR if that was the last error, else Z_OK. *)
Definition pcr_val (g : G) (rr : Z + Z) : Z :=
  match rr with inr _ => Z_ERRNO | inl _ => if g_err g =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK end.

(** close's C result. *)
Definition pcr_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

(** gzclose_r after gz_error returned [g1]. *)
Definition pcr_tail (g g1 : G) : @M St (option G * Z)%type :=
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, pcr_val g rr)))).

Lemma pcr_model_nz : forall (g : G) (pi po : ptr) (i : IS) s Q ms,
  g_mode g = GZ_READ -> g_size g <> 0 -> s_z (g_strm g) = ZInf i ->
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  implM usegs (gi_end gops i) s (fun _ st1 ms1 =>
    implM usegs (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) st1
      (fun _ st2 ms2 => implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st2 Q ms2) ms1) ms ->
  implM usegs (gzclose_r gops (Some g)) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g pi po i s Q ms Hm Hsz Ez Ein Eout H. unfold gzclose_r. rewrite Hm.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity). cbv iota.
  rewrite Ez, Ein, Eout. cbv iota.
  apply pcr_implM_gbind'. apply pcr_implM_gbind'. apply pcr_implM_gbind'.
  eapply implM_mono; [exact H|]. intros u st1 ms1 H1. cbv beta.
  apply pcr_implM_gret. apply evt_done. exact H1.
Qed.

Lemma pcr_model_z : forall (g : G) s Q ms,
  g_mode g = GZ_READ -> g_size g = 0 ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) s Q ms ->
  implM usegs (gzclose_r gops (Some g)) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g s Q ms Hm Hsz H. unfold gzclose_r. rewrite Hm, Hsz.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
  apply pcr_implM_gbind'. apply pcr_implM_gret. apply evt_done. exact H.
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE (own (Some g)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzclose_r.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
(** UBSan: the handle is 16-aligned (UTrap.handle_align), for gzclose_r's alignment check. *)
Hypothesis HAal : A mod 16 = 0.
Hypothesis Hgok : gz_ok g.
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : option G * Z => own (fst r))
                       (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
                          /\ rd_after usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A (fst r) s' m'
                          /\ (forall g0, Some g = Some g0 -> g_mode g0 = GZ_READ -> fst r = None))).

Local Notation PP := (addr (fst (g_path g))).
Local Notation PN := (zlen (snd (g_path g)) + 1).

Lemma pcr_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof using HA0 Hsp63 Hlo0 HlenE g lo addr Hs64 stack_of IS DS ptr. rewrite unsigned_lit; lia. Qed.

Lemma pcr_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof using HA0 Hsp63 Hlo0 HspE HlenE g lo addr Hs64 stack_of IS DS ptr.
  rewrite pcr_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** Between gzclose_r's calls: what the gz layer owns, the client framed since the entry, the frame. *)
Definition pcr_inv (st : St) (m : mem) (O : list (ptr * Z)) : Prop :=
  env c st m O (wz (bv_unsigned sp + -32)) tp lo /\ frame c sE st mE m sp [] /\ gcr_frame m sp ra s0 s1 s2.

Lemma pcr_after_call : forall st st' m m' O O',
  pcr_inv st m O -> frame c st st' m m' (wz (bv_unsigned sp + -32)) [] ->
  env c st' m' O' (wz (bv_unsigned sp + -32)) tp lo ->
  pcr_inv st' m' O' /\ stk usegs m' lo (bv_unsigned sp + -32) /\ mem_inv usegs m'.
Proof using HA0 Hsp63 Hlo0 HlenE g LAWS client addr Hs64 stack_of IS DS.
  intros st st' m m' O O' (Henv & Hfr & FR) Hfr' Henv'. laws.
  split; [split; [exact Henv'| split]|].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr'
                                            ltac:(rewrite pcr_sp'; lia) (fun x H => H))).
  - unfold gcr_frame in FR |- *. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx.
    eapply Labove; [exact Hfr'| rewrite pcr_sp'; lia| exact I].
  - split.
    + pose proof (Lstk _ _ _ _ _ _ _ Henv') as S. rewrite pcr_sp' in S.
      replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S.
    + exact (Lmi _ _ _ _ _ _ _ Henv').
Qed.

Lemma pcr_seg : forall st m m' O, pcr_inv st m O -> munch [] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  gcr_frame m' sp ra s0 s1 s2 -> pcr_inv st m' O.
Proof using HA0 Hsp63 Hlo0 HlenE g LAWS client addr Hs64 stack_of IS DS.
  intros st m m' O (Henv & Hfr & _) MU WM MI FR. laws.
  assert (MU' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr O) m m').
  { eapply munch_weaken; [|exact MU]. intros x _. exact I. }
  destruct (Lown c st m m' O _ tp lo Henv MU' WM MI) as [Henv1 Hfr1].
  split; [exact Henv1|]. split; [|exact FR].
  exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr1
                                          ltac:(rewrite pcr_sp'; lia) (fun x H => H))).
Qed.

(** The path's bytes, which gz_error reads. *)
Definition pcr_pm (m : mem) : Prop := u8arr usegs m PP (gz_bytes (snd (g_path g) ++ [0])).

Lemma pcr_pm_keeps : forall m m' K, pcr_pm m -> keeps usegs K m m' -> In (PP, PP + PN) K -> pcr_pm m'.
Proof using sp.
  intros m m' K Hp HK Hin. unfold pcr_pm in *. eapply GzCall.u8arr_agree; [exact Hp|].
  eapply keeps_agree_iv; [exact HK| exact Hin| lia|].
  unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
Qed.

Lemma pcr_pm_munch : forall m m' W, pcr_pm m -> munch W m m' -> wmono usegs m m' -> disjoint_from W PP PN -> pcr_pm m'.
Proof using sp.
  intros m m' W [Hb Hw] Hmu Hwm D. split.
  - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map, length_app.
    cbn [length]. replace (Z.of_nat (length (snd (g_path g)) + 1)) with PN by (unfold zlen; lia). exact D.
  - eapply wr_at_transport; [exact Hw| exact Hwm].
Qed.

Section Head.
Variables (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte).
(** The head as the handle has it, and as gz_error leaves it ([x.have], err, no message). *)
Local Notation hd0 :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g)
           (msg_addr addr g) (pad0_14 g pad0) pad1).
Local Notation hde h e :=
  (gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1).

(** close returned: free(state), and gzclose_r's return. *)
Lemma pcr_s6 : forall (rr : Z + Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE)] -> frm0 fc ->
  implM usegs (gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, pcr_val g rr))) st Q
    (MS (mkR (wz PC_GCR_CLOSE) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz (pcr_rc rr))
             a1 a2 a3 a4 a5 a6 a7 (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_CLOSE) fc None m (seg_rom usegs)).
Proof using HA0 Hsp63 Hlo0 HspE HlenE HenvE FREE LAWS client Hsf Hs64 cstack_of stack_of gbind_mbind gret_mret.
  intros rr st m F fc t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hfc. laws.
  pose proof Hinv as (Henv & Hfr & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_close with (A := A) (lo := lo) (rc := pcr_rc rr); first [exact FR | exact STK | exact MI | lia]. }
  intros ms1 H1.
  destruct H1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & FR1 & STK1 & MU1 & WM1 & MI1).
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  apply pcr_implM_gbind'.
  pose proof (FREE [] [] (g_self g) GZ_STATE_SIZE) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. apply pcr_implM_gret.
  rewrite ret_pc_even by (unfold PC_GCR_FST; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as ((Henv2' & Hfr02 & FR2) & STK2 & MI2).
  eapply evt_mono.
  { eapply gcr_after_free_state with (A := A) (lo := lo) (rc := pcr_rc rr) (err := g_err g);
      first [exact FR2 | exact STK2 | exact MI2 | (unfold pcr_rc; destruct rr; lia) | lia]. }
  intros ms3 H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU3 & WM3 & MI3 & STK3).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  unfold gcr_frame in FR2.
  pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 32 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
  pose proof (Lpop c st2 m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2' HenvE ltac:(rewrite pcr_sp'; lia)
                ltac:(rewrite pcr_sp'; exact STKt)) as Henv4.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr ([] ++ [])) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x _. exact I. }
  destruct (Lown c st2 m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
  split; [exact Henv5|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr02 Hfr5)|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [|split; [|split]].
  - rewrite pa_gzw_wz. unfold pcr_rc, pcr_val, gcr_result. destruct rr; reflexivity.
  - unfold pcr_val. destruct rr; [destruct (g_err g =? Z_BUF_ERROR)|]; unfold Z_BUF_ERROR, Z_OK, Z_ERRNO; lia.
  - unfold rd_after. split; [exact I|]. split; intros g0 E; discriminate E.
  - intros g0 _ _. reflexivity.
Qed.

(** free(path) returned: close(fd), then [pcr_s6]. *)
Lemma pcr_s5 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE)] -> rd_eof st (g_fd g) -> rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (gbind gops (c_close gops (g_fd g)) (fun rr =>
                 gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, pcr_val g rr)))) st Q
    (MS (mkR (wz PC_GCR_FPATH) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FPATH) fc None m (seg_rom usegs)).
Proof using Her Hmode Hgok HA0 Hsp63 Hlo0 HspE HlenE HenvE CLOSE FREE LAWS client Hsk Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros h e st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrd GH Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hgok as (_ & _ & _ & _ & Okfd & _). unfold in_int in Okfd.
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & Hfd0 & _).
  eapply implM_evt.
  { eapply gcr_after_free_path with (A := A) (lo := lo) (have := h) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (err := e)
      (msg := 0) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  apply pcr_implM_gbind'.
  pose proof (CLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(lia)) as CC. unfold call_contract in CC.
  eapply implM_mono.
  { change (wz GI_CLOSE) with (wz GZC_CLOSE).
    eapply CC; [exact (proj1 Hinv1)| cbv beta; split; [exact Hrd| reflexivity]| rewrite pcr_sp'; lia|
                exact pcr_sp_mod| exact Hfc]. }
  intros rr st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_CLOSE; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (Ec0 : c0 = wz (pcr_rc rr)).
  { destruct rr as [v|v]; cbv beta iota in Hres; [destruct Hres as [_ E]; rewrite E; reflexivity|].
    rewrite Hres, pa_gzw_wz. reflexivity. }
  subst c0.
  exact (pcr_s6 rr st2 m2 F2 fc2 v0 v1 v2 x9' c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 Hfc2).
Qed.

(** gz_error returned (no message, the head as it left it): free(path), then [pcr_s5]. *)
Lemma pcr_s4 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE); (fst (g_path g), PN)] -> rd_eof st (g_fd g) ->
  rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (pcr_tail g g) st Q
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_ERR) fc None m (seg_rom usegs)).
Proof using Her Hmode Hgok HA0 Hsp63 Hlo0 HspE HlenE HenvE CLOSE FREE rd_frame LAWS client Hsk Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros h e st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrd GH Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_error with (A := A) (lo := lo) (have := h) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (err := e)
      (msg := 0) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  unfold pcr_tail. apply pcr_implM_gbind'.
  pose proof (FREE [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) PN) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FPATH; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells usegs m2 A (hde h e)).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  exact (pcr_s5 h e st2 m2 F2 fc2 v0 v1 v2 x9' c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2
           (rd_frame c st st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 Hfc2).
Qed.

(** At gz_error(state, Z_OK, NULL): the call, then [pcr_s4]. *)
Lemma pcr_s3 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st Q
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz A) (wz 0) (wz 0)
             a3 a4 a5 a6 a7 (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros st m F fc t0 t1 t2 x9 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & _).
  pose proof Hdisj as D.
  change (ivs_disjoint ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A) (fp_of addr [(fst (g_path g), PN)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. rewrite Forall_forall in Hrng.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1)) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (Hrng _ Hin) as R. cbn [fst snd] in R. unfold zlen in R. lia. }
  pose proof (Lperm _ _ _ _ _ _ _ _ (perm_skip (g_self g, GZ_STATE_SIZE)
                (Permutation_cons_append (msg_allocs g) (fst (g_path g), PN))) Henv) as Henv'.
  pose proof (ERR g Z_OK None 0 [(fst (g_path g), PN)] nxt inp outp start skip how eof past rst pad0 pad1
                ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 ltac:(lia) Ok25 (or_introl eq_refl) HOr Hmok Hmr) as EC.
  cbv zeta in EC. unfold call_contract in EC.
  apply pcr_implM_gbind'.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc].
    cbv beta iota. split; [exact GH|]. split; [exact (conj (proj1 PM) Ok24)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity| reflexivity]. }
  intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
  destruct Herr' as (have' & err' & msg' & -> & _ & _).
  pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_ERR; lia).
  destruct (pcr_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as (Hinv2 & _ & _).
  exact (pcr_s4 have' err' st2 m2 F2 fc2 u0 u1 u2 x9 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 Hinv2
           (rd_frame c st st2 m m2 _ [] (g_fd g) Hfr2 Hrd) GH2 Hfc2).
Qed.

(** free(in) returned: the error part into s2, gz_error's call ([pcr_s3]). *)
Lemma pcr_s2 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st Q
    (MS (mkR (wz PC_GCR_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FIN) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Okerr & _).
  unfold in_int in Okerr.
  eapply implM_evt.
  { eapply gcr_after_free_in with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & (Hb0 & Hb1 & Hb2) & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0 b1 b2.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  assert (PM1 : pcr_pm m1) by (eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1| exact I]).
  exact (pcr_s3 st m1 F fc u0 u1 u2 x9' b3 b4 b5 b6 b7 u3 u4 u5 u6 Hinv1 Hrd GH1 PM1 Hfc).
Qed.

(** free(out) returned: free(in), then [pcr_s2]. *)
Lemma pcr_s1 : forall (pi : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  inp = addr pi ->
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gfree gops (Some pi)) st
    (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st' Q ms')
    (MS (mkR (wz PC_GCR_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FOUT) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros pi st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 Einp Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_free_out with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  assert (PM1 : pcr_pm m1) by (eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1| exact I]).
  pose proof (FREE [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), PN) :: msg_allocs g) pi (zlen (b_data (g_in g))))
    as FC.
  unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; rewrite Einp; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod|
                exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FIN; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. left. reflexivity. }
  exact (pcr_s2 st2 m2 F2 fc2 v0 v1 v2 x9' c0 c1 c2 c3 c4 c5 c6 c7 x18 v3 v4 v5 v6 Hinv2
           (rd_frame c st st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** inflateEnd returned: free(out), then [pcr_s1]. *)
Lemma pcr_s0 : forall (pi po : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  inp = addr pi -> outp = addr po ->
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) st
    (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st' Q ms')
    (MS (mkR (wz PC_GCR_IEND) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_IEND) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros pi po st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 Einp Eoutp Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_iend with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  assert (PM1 : pcr_pm m1) by (eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1| exact I]).
  apply pcr_implM_gbind'.
  pose proof (FREE [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), PN) :: msg_allocs g) po (zlen (b_data (g_out g)))) as FC.
  unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; rewrite Eoutp; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod|
                exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FOUT; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. right. left. reflexivity. }
  exact (pcr_s1 pi st2 m2 F2 fc2 v0 v1 v2 x9' c0 c1 c2 c3 c4 c5 c6 c7 x18 v3 v4 v5 v6 Einp Hinv2
           (rd_frame c st st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** A read handle with buffers: inflateEnd, then [pcr_s0]. *)
Lemma pcr_nz : forall (pi po : ptr) (i : IS) (ni ti no ao to : Z) (p1 p2 : list byte) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf i -> g_size g <> 0 ->
  inp = addr pi -> outp = addr po ->
  rw_cells usegs mE A hd0 ->
  rw_cells usegs mE (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  zri mE (A + GZ_OFF_STRM) i ->
  pcr_pm mE -> rd_eof sE (g_fd g) -> frm0 fc ->
  implM usegs (gzclose_r gops (Some g)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None mE (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HAal HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE IEND FREE rd_frame zri_frame law_below LAWS client Hsk Hsg Hsf Hse Hs64 close_stack end_stack cstack_of stack_of gbind_mbind gret_mret.
  intros pi po i ni ti no ao to p1 p2 F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
         Ein Eout Ez Hsz Einp Eoutp GH ZS ZR PM Hrd Hfc. laws.
  apply (pcr_model_nz g pi po i); [exact Hmode| exact Hsz| exact Ez| exact Ein| exact Eout|].
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgok as (_ & _ & _ & _ & _ & Oksz & _).
  eapply implM_evt.
  { eapply gcr_to_iend with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact STK | exact GH | exact MI | exact Hmode | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  (* the frame pushed *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pcr_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in Hbelow.
  pose proof (Forall_inv_tail Hbelow) as Hbo.
  rewrite Forall_forall in Hbo.
  pose proof Hdisj as D.
  change (ivs_disjoint ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  (* the stream's allocations among the handle's *)
  assert (Hib : forall iv, In iv (fp_of addr (iblocks i)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (PP, PP + PN) (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  (* the path is disjoint from the stream's allocations *)
  assert (Dpath : Forall (fun jv => PP + PN <= fst jv \/ snd jv <= PP) (fp_of addr (iblocks i))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply pcr_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  assert (HKx : disj_all ((A + GZ_OFF_STRM + ZSTREAM_PUB, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i))
                         [(A, A + GZ_OFF_STRM); (PP, PP + PN)]).
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply pcr_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hib _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply pcr_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  assert (EO : own (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                               :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g) ++ iblocks i).
  { unfold owned, gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  rewrite EO in Henv1.
  (* what inflateEnd reads, carried over the frame push *)
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
    rewrite zs_head_size. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *. lia. }
  assert (ZR1 : zri m1 (A + GZ_OFF_STRM) i).
  { eapply zri_frame; [exact ZR| exact MU1| exact WM1| |].
    - cbn [disjoint_from]. split; [|exact I]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia.
    - rewrite Forall_forall. intros jv Hj. pose proof (Hbo _ (Hib _ Hj)) as Hb. cbn [disjoint_from].
      split; [lia| exact I]. }
  assert (PM1 : pcr_pm m1).
  { eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1|]. pose proof (Hbo _ Hpin) as Hb. cbn [fst snd] in Hb.
    cbn [disjoint_from]. split; [lia| exact I]. }
  (* the stream in the handle's block, its allocations apart from it, the kept intervals owned *)
  assert (HOS : owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                               :: (fst (g_path g), PN) :: msg_allocs g)
                  [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HSEP : Forall (fun iv => A + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= A + GZ_OFF_STRM)
                   (fp_of addr (iblocks i))).
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hib _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  assert (HKO : forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                         :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g)
                                        ++ iblocks i) sp' [(A, A + GZ_OFF_STRM); (PP, PP + PN)]).
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists A, (A + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists PP, (PP + PN). split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|].
      cbn [fst snd]. lia. }
  (* the stream's allocations are not NULL *)
  assert (HIP : Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i))).
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hib _ Hj). }
    exact (proj1 (R _ Hj')). }
  (* inflateEnd *)
  pose proof (IEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), PN) :: msg_allocs g)
                (A + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to i p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(pose proof HAal; unfold GZ_OFF_STRM; lia) HIP) as IC.
  unfold call_contract in IC.
  eapply implM_mono.
  { change (wz GI_INFLATEEND) with (wz GZC_INFLATEEND).
    eapply IC; [exact Henv1| cbv beta; split; [exact ZS1| split; [exact ZR1| split; [reflexivity| exact (HKO _)]]]
               | rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc]. }
  intros rc st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_IEND; lia).
  destruct (pcr_after_call sE st2 m1 m2 _ _ (conj Henv1 (conj Fr1 FR1)) Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|]. right. left. reflexivity. }
  exact (pcr_s0 pi po st2 m2 F2 fc2 v0 v1 v2 x9 c0 c1 c2 c3 c4 c5 c6 c7 s2 v3 v4 v5 v6 Einp Eoutp Hinv2
           (rd_frame c sE st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** A read handle without buffers: gz_error at once ([pcr_s3]). *)
Lemma pcr_z : forall (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  g_size g = 0 -> rw_cells usegs mE A hd0 -> pcr_pm mE -> rd_eof sE (g_fd g) -> frm0 fc ->
  implM usegs (gzclose_r gops (Some g)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None mE (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HAal HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame law_below LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hsz0 GH PM Hrd Hfc. laws.
  apply (pcr_model_z g); [exact Hmode| exact Hsz0|].
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Okerr & _).
  unfold in_int in Okerr.
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hz0 & _).
  pose proof (Hz0 Hsz0) as Ezn.
  eapply implM_evt.
  { eapply gcr_size0_to_error with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact STK | exact GH | exact MI | exact Hmode | exact Hsz0 | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & (Hb0 & Hb1 & Hb2) & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0 b1 b2.
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pcr_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  assert (EO : own (Some g) = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g).
  { unfold owned, gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
    replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
  rewrite EO in Henv1.
  assert (PM1 : pcr_pm m1).
  { eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1|].
    pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb. rewrite EO in Hb.
    cbn [fp_of map] in Hb. pose proof (Forall_inv (Forall_inv_tail Hb)) as Hp. cbn [fst snd] in Hp.
    cbn [disjoint_from]. split; [lia| exact I]. }
  exact (pcr_s3 sE m1 F fc u0 u1 u2 x9 b3 b4 b5 b6 b7 u3 u4 u5 u6 (conj Henv1 (conj Fr1 FR1)) Hrd GH1 PM1 Hfc).
Qed.

End Head.
End Paths.

Theorem gzclose_r_ok :
  gzclose_r_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using ERR CLOSE IEND FREE rd_frame zri_frame law_below law_img LAWS client Halign Hsk Hsg Hsf Hse Hs64 close_stack end_stack cstack_of gbind_mbind gret_mret.
  unfold gzclose_r_stmt, gz_contract, call_contract. intros f file Hapi. pose proof (api_er f Hapi) as Her.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hrok). laws.
  change (wz (gzio_pc_u FGzclose_r)) with (wz GZ_CLOSE_R).
  destruct f as [g|].
  2: { (* NULL: Z_STREAM_ERROR *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzclose_r. apply pcr_implM_gret. eapply evt_mono; [apply gcr_null|]. intros ms' (a1' & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|]. split; [unfold Z_STREAM_ERROR; lia|].
    split; [unfold rd_after; split; [exact I|]; split; intros g' E; discriminate E|].
    intros g' E. discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & _).
  unfold in_int in Ok4, Ok5.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hmode|Hmode].
  2: { (* not a read handle: Z_STREAM_ERROR *)
    unfold gzclose_r.
    replace (negb (g_mode g =? GZ_READ)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hmode); reflexivity).
    cbv iota. apply pcr_implM_gret. eapply evt_mono.
    { eapply gcr_notread with (A := addr (g_self g)) (md := g_mode g); first [exact Hhead | exact Hmode | lia]. }
    intros ms' (b1 & b2 & b3 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|]. split; [unfold Z_STREAM_ERROR; lia|].
    split; [unfold rd_after; exact (conj Hf0 (conj Her Hrok))|].
    intros g' E Hm'. injection E as <-. contradiction. }
  pose proof Hmem as (_ & _ & _ & Hpm & _).
  pose proof (Hrok g eq_refl Hmode) as Hrd.
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - eapply (pcr_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact Hgok |
             exact Hmode | exact Her | exact Hdisj | exact Hrng | exact Hsz0 | exact Hhead | exact Hpm | exact Hrd |
             exact Hfc | lia].
  - destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hz1 & _).
    destruct (Hz1 Hsz) as [i Ez].
    pose proof Hfields as (Fin & Fout & _).
    destruct (Fin Hsz) as (pi & Ein & Einp).
    destruct (Fout (conj Hsz (or_introl Hmode))) as (po & Eout & Eoutp).
    unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as (ZR & _ & _).
    eapply (pcr_nz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact Hgok |
             exact Hmode | exact Her | exact Hdisj | exact Hrng | exact Ein | exact Eout | exact Ez | exact Hsz |
             exact Einp | exact Eoutp | exact Hhead | exact Hzs | exact ZR | exact Hpm | exact Hrd | exact Hfc | lia].
Qed.

End CloseR.
