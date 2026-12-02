(* SPDX-License-Identifier: MIT *)
(** * GzBS.GzWalkAS — what S2's walks share on the ASan image

    - [art_live_store]: a store inside a live chunk keeps [ART] ([af_frame] at the stack top: the stored bytes are
      the client's, [in_live]).
    - [asta_eq], [implMA_evt_eq]: WalkB's [implMA_evt] whose continuation starts at one named machine state.
    - [env_own_writeA]: the instance law [law_own_write] without the free stack (GzInst.GzObl's [gm_own_write]),
      the form [GzLeafB.head_write_okA] takes.
    - [head_storeA]: after stores into the state block's 128-byte head (a walk past its frame push), [env_A], the
      caller's frame, the handle and [rt_after] again.
    A runtime callee (free) goes by the kit's [GzB.RtCalleesB.implMA_callAu]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section ArtStore.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma art_live_store : forall Σ (m m' : mem) p n a b, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p <= a -> b <= p + n ->
  munch [(a, b)] m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof.
  intros Σ m m' p n a b H Hin Ha Hb MU WM.
  pose proof (af_sp0_range RT AF Σ m H) as R. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in R.
  apply (af_frame RT AF Σ m m' USTACK_TOP H); [unfold STACK_WIN, USTACK_TOP; lia| |exact WM].
  intros x Hx. apply MU. cbn [outside]. split; [|exact I]. intros Hab. apply Hx. right; right; left.
  exists p, n. split; [exact Hin| lia].
Qed.

End ArtStore.

(** An ASTA config's restricted machine state, named. *)
Lemma asta_eq : forall (RT : rt_sig) Σ PMc (Pm : machine_state -> Prop) c, ASTA RT Σ PMc Pm c ->
  exists ms, Pm ms /\ ASTA RT Σ PMc (eq ms) c.
Proof.
  intros RT Σ PMc Pm c (H1 & H2 & H3 & H4). eexists. split; [exact H2|].
  split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

Section EvtEq.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St A : Type}.

(** [WalkB.implMA_evt] whose continuation starts at one named machine state (a callee's [entry_st]). *)
Lemma implMA_evt_eq : forall (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (WalkB.pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall ms' c', Pm' ms' -> ASTA RT Σ (WalkB.pin PMc mo0) (eq ms') c' -> implMA bsegs node nstep obsF act s Q c') ->
  implMA bsegs node nstep obsF act s Q c.
Proof.
  intros act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  eapply (WalkB.implMA_evt RT AF nstep Hnobs); [exact HM| exact HA| exact Hw|].
  intros c' H. destruct (asta_eq RT Σ _ Pm' c' H) as (ms & HP & HE). exact (Hk ms c' HP HE).
Qed.

End EvtEq.

Section HeadStore.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Notation owned := (GzContracts.owned dblocks iblocks).

Lemma env_own_writeA : forall c s m m' O sp tp lo, env c s m O sp tp lo ->
  munch (fp_of addr O) m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [].
Proof.
  intros c s m m' O sp tp lo E MU WM MI.
  pose proof Hlaws as (_ & _ & _ & _ & Lown & _).
  apply (Lown c s m m' O sp tp lo E); [| exact WM | exact MI].
  eapply munch_weaken; [| exact MU]. intros x [_ H]. exact H.
Qed.

Lemma head_storeA : forall Σ c s (m m0 m1 : mem) (g g' : G) sp tp lo
    nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  frame c s s m m0 sp [] -> wmono bsegs m m0 ->
  env c s m0 (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) (owned (Some g)) ->
  incl (cl_live c) (rt_live RT Σ) -> incl (cl_frames c) (rt_frames RT Σ) ->
  (length (rt_live RT Σ) <= length (cl_live c) + length (owned (Some g)))%nat ->
  ART RT Σ m0 -> stk bsegs m0 lo (bv_unsigned sp) -> addr (g_self g) + 136 <= lo ->
  In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ) ->
  rw_cells bsegs m0 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m0 g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m0 (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + 136)] m0 m1 -> wmono bsegs m0 m1 -> mem_inv bsegs m1 ->
  (* 1.4 (GzBS/GzLeafB's head_write_okA): the head is 136 bytes and lays junk / again through [pad0_14] *)
  rw_cells bsegs m1 (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g')
             (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gz_ok g' -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g')) sp tp lo /\ frame c s s m m1 sp []
  /\ gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m1 (addr (g_self g)) (Some g')
  /\ rt_after RT Σ (bv_unsigned sp) lo m m1.
Proof.
  intros Σ c s m m0 m1 g g' sp tp lo nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hfr0 WM0 Henv0 Htp Hlive Hcl Hcf Hbd HART0 Hstk0 Hlo Hin Hzs Hf Hmem Hz Hdisj Hrng MU WM Hmi Hhead' Hf' Eself
         Ein Eout Epath Emsg Estrm Esize Emode Edirect Hok' Hnz Hhi.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & _).
  destruct (head_write_okA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame env_own_writeA
              zrd_frame zri_frame c s m0 m1 g g' sp tp lo nxt inp outp start skip ni no ti to how eof past rst ao
              pad0 pad1 p1 p2 Henv0 Hzs Hf Hmem Hz Hdisj Hrng MU WM Hmi Hhead' Hf' Eself Ein Eout Epath Emsg Estrm
              Esize Emode Edirect Hok' Hnz Hhi) as (Henv1 & Hfr1 & Hgzf1).
  assert (Ealloc : owned (Some g') = owned (Some g)).
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs.
    rewrite Eself, Ein, Eout, Epath, Emsg, Estrm, Esize. reflexivity. }
  unfold GZ_STATE_SIZE in Hin.
  split; [split; [exact Henv1| split; [exact Htp| split; [rewrite Ealloc; exact Hlive| split; [exact Hcl| split; [exact Hcf| rewrite Ealloc; exact Hbd]]]]]|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr0 Hfr1)|].
  split; [exact Hgzf1|].
  split; [exact (art_live_store RT AF Σ m0 m1 _ _ (addr (g_self g)) (addr (g_self g) + 136) HART0 Hin ltac:(lia) ltac:(lia) MU WM)|].
  split; [exact Hmi|]. split; [exact (wmono_trans bsegs _ _ _ WM0 WM)|].
  eapply (stk_transport_disjoint bsegs); [exact Hstk0| exact MU| exact WM|].
  cbn [disjoint_from]. split; [lia| exact I].
Qed.

End HeadStore.
