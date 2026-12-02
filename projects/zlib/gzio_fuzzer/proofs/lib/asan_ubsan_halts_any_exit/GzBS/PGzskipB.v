(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGzskipB — [BSkipStmtB.gz_skip_stmtB] on gzio's both image (zlib 1.4)

    gz_skip's loop is a fuel induction at its head [GSK_L] over [Gz.GzRead.gz_skip_loop]:
    - bytes in out: [gz_skip_have] ([PGzskipBW.gsk_have_done] / [gsk_have_more]): skip now 0 returns 0, else the
      head again with out empty;
    - out empty at the end of the input ([gz_er]: avail_in = 0): skip := 0, past := 1, return 0, after
      gz_error(state, Z_BUF_ERROR, "unexpected end of file") inside a gzip member with err = Z_OK, by its contract;
    - out empty, eof clear: gz_fetch by its contract ([PGzfetchB.gz_fetch_stmtAE]; once on the empty file: it keeps
      out empty, and its 0 comes with eof set), then -1 returns -1, and 0 goes to the skip test (skip is kept, so to
      the head, now at the end of the input).
    The section's budget: gz_skip's frame (144 bytes) above gz_fetch's and gz_error's stacks; one gz_fetch and one
    gz_error at most. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require PFetch PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB GzKeepB GzReadKitB WalkB KitB GzSkipKitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzfetchB PGzlookB PGzavailB PGzdecompB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require KitBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import BSkipStmtB PGzskipBW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpcf : pc_of FGz_fetch = GSK_FETCH.
Hypothesis Hpce : pc_of FGz_error = GSK_ERR.
Variable skip_stack : Z.
Hypothesis Hstk : 144 + RT_STACK <= skip_stack /\ 144 + stack_of FGz_fetch <= skip_stack
                  /\ 144 + stack_of FGz_error <= skip_stack.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** gz_skip's own budget: gz_fetch once and gz_error once at most. *)
Variables (skip_fk : nat) (skip_cr : Z) (skip_lv : nat).
Hypothesis Hres : (fk_of FGz_fetch <= skip_fk)%nat /\ (fk_of FGz_error <= skip_fk)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_error /\ cr_of FGz_fetch + cr_of FGz_error <= skip_cr
                  /\ (lv_of FGz_fetch + lv_of FGz_error <= skip_lv)%nat.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FETCHAE :
  PGzfetchB.gz_fetch_stmtAE gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.
(** errno's cell at every env (GzB/GzErrno14B). *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).
Local Notation rlive := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation sres := (skip_res addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

(** The loop's model steps with the stops as [mret] (the walks' last stretch, [implMA_ret_evt]). *)
Lemma skm_have : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c, x_have (g_x g) <> 0 ->
  (g_skip (gz_skip_have g) = 0 -> implMA (mret (gz_skip_have g, 0)) s Q c) ->
  (g_skip (gz_skip_have g) <> 0 -> implMA (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q c) ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh H0 H1. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gret gops gret_mret nstep). cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0) eqn:E.
  - rewrite gret_mret. apply H0. apply Z.eqb_eq. exact E.
  - apply H1. apply Z.eqb_neq. exact E.
Qed.

Lemma skm_eof : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c, x_have (g_x g) = 0 -> g_eof g <> 0 ->
  s_ain (g_strm g) = 0 ->
  implMA (if (g_how g =? GZIP) && (g_err g =? Z_OK)
          then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof) else gret gops g) s
    (fun g' s' c' => implMA (mret (set_past 1 (set_skip14 0 g'), 0)) s' Q c') c ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb].
  apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros g' s' c' H'. cbv beta.
  apply (sk_gret gops gret_mret nstep). cbv beta iota. rewrite gret_mret. exact H'.
Qed.

Lemma skm_fetch : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implMA (gz_fetch gops gfuel g) s
    (fun r s' c' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then implMA (mret (fst r, -1)) s' Q c'
                    else if g_skip (fst r) =? 0 then implMA (mret (fst r, 0)) s' Q c'
                    else implMA (gz_skip_loop gops gfuel n (fst r)) s' Q c') c ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb Z.eqb].
  apply (sk_gbind gops gbind_mbind nstep Hnobs). apply (sk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros [ga ra] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota.
  destruct ((ra =? -1) && (x_have (g_x ga) =? 0)).
  - apply (sk_gret gops gret_mret nstep). cbv beta iota. rewrite gret_mret. exact H'.
  - apply (sk_gret gops gret_mret nstep). cbv beta iota.
    destruct (g_skip ga =? 0); [rewrite gret_mret; exact H'| exact H'].
Qed.

(** "unexpected end of file" (0x22d00): a literal the runtime keeps addressable, with one 0 byte of rodata after
    its NUL (PGzungetcOkB's [uA_elit] .. [uA_emsg_cstr] at gz_skip's message). *)
Lemma sk_elit : ro_litA RT GSK_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  assert (E : zlen msg_unexpected_eof + 1 = 23) by reflexivity. rewrite E.
  unfold ro_litA, GSK_EMSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 Hart0. pose proof (af_acc_lits RT AF Σ0 m0 Hart0) as H. rewrite Forall_forall in H.
  apply (H (0x22d00, 23)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

Lemma sk_emsg_ro : ro_bytes bsegs GSK_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GSK_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma sk_emsg_slack : ro_bytes bsegs (GSK_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GSK_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma sk_emsg_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GSK_EMSG msg_unexpected_eof.
Proof.
  intros m Hmi. split.
  - unfold GSK_EMSG. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_unexpected_eof. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variable Σ : rts RT.
Local Notation A := (addr (g_self g0)).
Local Notation usp := (bv_unsigned sp).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : usp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= usp - skip_stack.
Hypothesis HfkE : (length (rt_frames RT Σ) + skip_fk <= FRAMES_MAX)%nat.
Hypothesis HcrE : skip_cr <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat skip_lv <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hm0 : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.
Hypothesis Hsk0 : 0 < g_skip g0 < 2 ^ 63.
Hypothesis Hpos0 : x_pos (g_x g0) + g_skip g0 <= POS_MAX.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

(** gz_skip's contract's post at this call. *)
Definition skQ (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r))) (sres g0 A) r s' ms'
                  /\ rt_after_f RT Σ' usp lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - skip_cr <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + skip_lv)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some (fst r))).

(** The handle's fd is the entry's, its position no lower, the pending skip plus the position no higher, x.have no
    higher (skip_res' conjuncts). *)
Definition skpos (g : G) : Prop :=
  g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g) /\ 0 <= g_skip g
  /\ x_pos (g_x g) + g_skip g <= x_pos (g_x g0) + g_skip g0
  /\ x_have (g_x g) <= x_have (g_x g0).

Definition skfrom (g : G) : Prop := skpos g /\ (g_size g0 <> 0 -> g_size g <> 0).

Lemma sk_facts : 0x7fff7f800000 <= lo /\ lo <= usp - 144 /\ usp + 16 <= USTACK_TOP /\ usp mod 16 = 0
                 /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= usp - 144 /\ 0 < A /\ A + 248 < 2 ^ 47.
Proof.
  pose proof HgfE as [_ Hok]. destruct (Hok g0 eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'.
  unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _).
  split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|]. split; [exact LOW|]. split; [ul|].
  split; [exact HA0| ul].
Qed.

Lemma sk_sp' : bv_unsigned (wz (usp + -144)) = usp + -144.
Proof. pose proof sk_facts as (LOS & LO & SPH & _). apply unsigned_lit. unfold USTACK_TOP in SPH. lia. Qed.

(** errno's cell at any env of this caller (law_errno_cellA at
    tp = TP_A). *)
Lemma sk_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** a cell at or above lo (gz_skip's frame) is outside
    errno's cell (below lo, errno_cell_lawA). *)
Lemma sk_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

(** In gz_skip's body: what the gz layer owns at the frame's sp, the client framed since the entry, gz_skip's frame,
    the handle, the runtime at [Σ'] with at most [crs] credits and [lvs] live chunks spent, the live chunks kept. *)
Definition skinv (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m : mem) (g : G) (j : list byte) (b8 b16 b24 : word)
    : Prop :=
  envA Σ' c st m (owned (Some g)) (wz (usp + -144)) tp lo
  /\ frame c sE st mE m sp ERRNO_IV
  /\ rw_cells bsegs m (usp + -144) (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
  /\ gzh st m A (Some g) /\ gz_er (Some g) /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st
  /\ ART RT Σ' m
  /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
  /\ rt_credit RT Σ - crs <= rt_credit RT Σ'
  /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvs)%nat
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g))
  /\ skfrom g.

(** The frame's stack from its cells. *)
Lemma sk_stkf : forall (m : mem) j b8 b16 b24,
  rw_cells bsegs m (usp + -144) (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  stk bsegs m (usp + -144) usp.
Proof.
  intros m j b8 b16 b24 FR.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as S. unfold gsk_frame in S. cbn [cells_size csize Nat.add] in S.
  replace (usp + -144 + Z.of_nat 144) with usp in S by lia. exact S.
Qed.

(** After the frame's own stores (below the entry's sp): the world at the lower sp, the handle as it was. *)
Lemma sk_push : forall (m1 : mem),
  munch [(usp - 144, usp)] mE m1 -> wmono bsegs mE m1 -> mem_inv bsegs m1 ->
  envA Σ c sE m1 (owned (Some g0)) (wz (usp + -144)) tp lo /\ ART RT Σ m1 /\ frame c sE sE mE m1 sp []
  /\ gzh sE m1 A (Some g0).
Proof.
  intros m1 MU1 WM1 MI1.
  pose proof sk_facts as (LOS & LO144 & USPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof (Lssep _ _ _ _ _ _ _ HenvE0) as Hssep.
  split.
  { split; [| split; [exact HtpE| split; [exact HliveE| split; [exact HclE| split; [exact HcfE| exact HbdE]]]]].
    apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -144)) tp lo HenvE0);
      [rewrite sk_sp'; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  split.
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul. }
  split.
  { exact (Lloc c sE mE m1 sp [] (usp - 144) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])). }
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps bsegs _ _ mE m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [xa ya] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 HgfE
           (proj1 (pf_api_read g0 Her0 Hm0 g0 eq_refl)) KEEP).
Qed.

(** gz_skip's return with [r] in a0, after writes [W] inside its frame and what the handle owns. *)
Definition skret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra (wz usp) gp tp t0' t1' t2' s0 s1 (wz r) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp /\ P m'.

(** The return: the contract's post (PGzungetcOkB's [uA_exit_b] at gz_skip). *)
Lemma sk_exit : forall (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (st : St) (m : mem) (g g' : G) (r : Z)
    (W : list (Z * Z)) (P : mem -> Prop) (F : bvmap 5 word) (fc : bv 32) (Pm : machine_state -> Prop) (cf : config),
  envA Σ' c st m (owned (Some g)) (wz (usp + -144)) tp lo -> frame c sE st mE m sp ERRNO_IV -> ART RT Σ' m ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  rt_credit RT Σ - skip_cr <= rt_credit RT Σ' ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + skip_lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some g)) ->
  stk bsegs m (usp + -144) usp -> mat_stable PM' -> ASTA RT Σ' (pin PM' mo') Pm cf ->
  (forall ms, Pm ms -> evt bsegs (skret r W P F fc m) ms) ->
  sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) ->
  (forall m', munch W m m' -> wmono bsegs m m' -> ART RT Σ' m') ->
  (forall m', P m' -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> gzh st m' A (Some g')) ->
  gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st -> owned (Some g') = owned (Some g) ->
  skpos g' -> (r = 0 \/ r = -1) -> (r = 0 -> g_skip g' = 0) -> (r = 0 -> g_size g0 <> 0 -> g_size g' <> 0) ->
  frm0 fc ->
  implMA (mret (g', r)) st skQ cf.
Proof.
  intros Σ' PM' mo' st m g g' r W P F fc Pm cf Henv Hfr ART' FRS SP0 VS0 CR LV LK STKf HM' HA Hw Hsub AMW HG Her' Hm'
         Hrok' Eo Hfrom Hr Hr0 Hsz Hfc.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof HenvE as (HenvE0 & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -144)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite sk_sp'; lia) ltac:(rewrite sk_sp'; exact STKf)) as Henvsp.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' PM' mo' Pm _ cf HM' HA).
  { exact Hw. }
  intros c' HA'. exists Σ'.
  split; [| split; [exact FRS| split; [exact CR| split; [exact SP0| split; [exact VS0|
    split; [exact LV| cbn [fst]; rewrite Eo; exact LK]]]]]].
  destruct (asta_unpin RT Σ' PM' mo' _ c' HA') as [HA'' _].
  apply (asta_mono RT Σ' (fun _ => True) _ _ c' (asta_true RT Σ' PM' _ c' HA'')).
  intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST & HP).
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  pose proof Hfrom as (Ef & Hp1 & Hs0 & Hp2 & Hxh).
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [cbn [fst]; rewrite Eo; split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl|
              split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    unfold skip_res. cbn [fst snd].
    split.
    + unfold rd_res. split; [rewrite gzw_wz; reflexivity|]. split; [exact Hr|]. split; [exact Hm'|].
      unfold rd_after. split; [exact (HG m' HP MU WM MI)|]. split; [exact Her'| exact Hrok'].
    + split; [lia|]. split; [exact Ef|]. split; [exact Hr0|]. split; [exact Hsz|]. split; [lia|].
      split; [lia| exact (sk_eca _ _ _ _ _ _ Henv1)].
  - cbn [ms_mem]. split; [exact (AMW m' MU WM)| split; [exact MI| exact ST]].
Qed.

(** The handle's head as the walks take it, and the rest of the relation (PGzungetcOkB's [uA_rel], [gz_head] only). *)
Lemma sk_rel : forall (st : St) (m : mem) (g : G), gzh st m A (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
    rw_cells bsegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
    /\ rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem bsegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ how = g_how g /\ eof = g_eof g /\ past = g_past g /\ skip = g_skip g.
Proof.
  intros st m g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Eskip & _). destruct (Hfrd Hm) as (_ & Ehw & Eef & Eps).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|].
  split; [exact Hz|]. split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|].
  split; [exact Hgok|]. split; [exact H0|]. split; [exact H1|].
  split; [exact Ehw|]. split; [exact Eef|]. split; [exact Eps| exact Eskip].
Qed.

(** The handle after writes to its head only: the relation at the new memory (PGzungetcOkB's [uA_head_move], its
    relation half). *)
Lemma sk_rel_move : forall (st : St) (m m' : mem) (g g' : G)
    nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2,
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  A = addr (g_self g) -> gz_er (Some g) -> g_mode g = GZ_READ -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 ->
  munch [(A, A + 136)] m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' A (head_cells addr g' nxt' inp outp start skip' how eof past' rst pad0 pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g -> g_strm g' = g_strm g ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> g_msg g' = g_msg g ->
  gz_live g' = gz_live g -> owned (Some g') = owned (Some g) -> gz_ok g' ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hzs Hfields Hmem Hz Hdisj Hrng Hfile Her Hm HA' HA63 MU WM GH' Hf' Eself Ein Eout Epath Estrm Esize Emode
         Edir Emsg Elive Eo Hok'.
  split; [split; [rewrite Eself; exact Hfile|]|].
  - assert (Kt : keeps bsegs (GzKeepB.tail_K addr dblocks iblocks g') m m').
    { apply (disj_all_keeps bsegs _ _ m m' MU WM). unfold disj_all, GzKeepB.tail_K. constructor.
      - cbn. rewrite Eself, <- Hfile. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
      - apply Forall_forall. intros iv Hiv.
        assert (Hiv' : In iv (fp_of addr (gz_owned dblocks iblocks g))).
        { pose proof Eo as Eo'. unfold GzContracts.owned, gz_allocs in Eo'. injection Eo' as _ Eo'.
          rewrite <- Eo'. exact Hiv. }
        pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
        destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv'). cbn.
        rewrite <- Hfile in Hd. unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
    assert (GH'' : rw_cells bsegs m' (addr (g_self g)) (head_cells addr g' nxt' inp outp start skip' how eof past' rst
                                                         pad0 pad1)) by (rewrite <- Hfile; exact GH').
    rewrite Hfile in Hzs, Hz |- *.
    exact (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt' inp outp start
             skip' ni no ti to how eof past' rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
             (proj1 (pf_api_read g Her Hm g eq_refl)) Eself Ein Eout Epath Estrm Esize Emode Edir Elive
             (or_intror Emsg) Kt GH'' Hf').
  - intros g1 E. injection E as <-. split; [exact Hok'|]. split; [exact HA'| exact HA63].
Qed.

(** gz_skip's loop registers at its head (the walks' [SKR]). *)
Local Notation SKRR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -144)) gp tp t0 t1 t2 (wz A) (wz (A + 112)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A + 8)) (wz (A + 16)) (wz (A + 88)) (wz (A + 144)) (wz (A ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB))
       (wz ((A + 88) ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB))
       t3 t4 t5 t6).

(** The end of the input at the head (x.have = 0, eof set; avail_in is 0 by [gz_er]), when no gz_error is raised:
    skip := 0, past := 1, return 0. *)
Lemma sk_end_go : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs <= skip_cr -> (lvs <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> (g_how g <> GZIP \/ g_err g <> Z_OK) -> frm0 fc ->
  implMA (mret (set_past 1 (set_skip14 0 g), 0)) st skQ cf.
Proof.
  intros crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HA Eh0 He Hne Hfc.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (sk_stkf m _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Ehw & Eef & Eps
    & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _).
  unfold in_int in Ok18.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  unfold head_cells in GH. rewrite Eh0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  set (g' := set_past 1 (set_skip14 0 g)).
  eapply (sk_exit Σ' PM' mo' st m g g' 0 [(A, A + 136)]
            (fun m' => rw_cells bsegs m' A
                         (gz_head 0 nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                            (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) 1 (g_level g) (g_strategy g) rst 0
                            (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1))
            F fc _ cf Henv Hfr ART' FRS SP0 VS0 ltac:(lia) ltac:(lia) LK STKf HM' HA).
  - intros ms <-. eapply evt_mono.
    { eapply (gsk_end_ret RT AF);
        first [ exact HA0 | exact HA8 | exact HAh | exact ART' | exact LOW' | exact INA | exact FR | exact STK
              | exact LOS | exact LO | exact SPH | exact HAlo' | exact GH | exact Hzs0 | exact He | exact Hne | exact MI
              | (unfold LOOK, GZIP in Ehow; lia) | (destruct Heof as [E|E]; rewrite E; lia) | lia ]. }
    intros ms (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST1 & GH1 &
               ZP1 & MU1 & WM1 & MI1).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m1.
    split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1| exact GH1].
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
  - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia].
  - intros m1 GH1 MU1 WM1 MI1.
    eapply (sk_rel_move st m m1 g g' nxt nxt inp outp start (g_skip g) 0 ni no ti to (g_how g) (g_eof g) (g_past g) 1
              rst ao pad0 pad1 p1 p2 Hzs Hfields Hmem Hz Hdisj Hrng Hfile Her Hm HA' HA63 MU1 WM1);
      [ (unfold g', head_cells;
         change (msg_addr addr (set_past 1 (set_skip14 0 g))) with (msg_addr addr g);
         change (pad0_14 (set_past 1 (set_skip14 0 g)) pad0) with (pad0_14 g pad0);
         cbn [set_past set_skip14 set_skip set_seek g_x g_mode g_fd g_path g_size g_want g_direct g_how g_eof g_past
              g_level g_strategy g_skip g_seek g_err x_have x_pos];
         rewrite Eh0; exact GH1)
      | (apply (sk_past_fields addr (set_skip14 0 g) inp outp nxt start 0 ni no (g_how g) (g_eof g) (g_past g) rst ao);
           [| exact Hm];
         exact (sk_skip14_fields addr g 0 inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                  Hfields))
      | reflexivity ..
      | (apply sk_past_ok; apply sk_skip14_ok; [exact Hgok| lia]) ].
  - apply sk_past_er. apply sk_skip14_er. exact Her.
  - exact Hm.
  - intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm).
  - reflexivity.
  - split; [exact Ef|]. split; [exact Hp1|]. split; [cbn; lia|]. split; [cbn; lia|].
    first [ (cbn; lia) | (change (x_have (g_x g')) with (x_have (g_x g)); lia) ].
  - left; reflexivity.
  - intros _; reflexivity.
  - intros _ E; exact (Hsz E).
  - exact Hfc.
Qed.

(** The head at the end of the input (x.have = 0, eof set; avail_in is 0 by [gz_er]), any fuel: skip := 0, past := 1
    and the return; inside a gzip member with no error yet, gz_error(state, Z_BUF_ERROR, "unexpected end of file")
    first, by its contract (it keeps x.have) (PGzungetcOkB's [uA_loop_eof] at gz_skip). *)
Lemma sk_loop_eof : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_error <= skip_cr -> (lvs + lv_of FGz_error <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_eof g <> 0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st skQ cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HFD HA Eh0 He Hfc.
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (sk_stkf m _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Ehw & Eef & Eps
    & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Ok18 as Ok18i. unfold in_int in Ok18i.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (Heof1 : g_eof g = 1) by (destruct Heof as [E|E]; [exfalso; exact (He E)| exact E]).
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  apply skm_eof; [exact Eh0| exact He| exact Eain|].
  destruct (Z.eqb_spec (g_how g) GZIP) as [Ehg|Nhg]; cbn [andb].
  2: { rewrite gret_mret. apply (implMA_retF nstep). cbv beta.
       exact (sk_end_go crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
                ltac:(lia) ltac:(lia) Hinv HM' HA Eh0 He (or_introl Nhg) Hfc). }
  destruct (Z.eqb_spec (g_err g) Z_OK) as [Ee0|Nee].
  2: { rewrite gret_mret. apply (implMA_retF nstep). cbv beta.
       exact (sk_end_go crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
                ltac:(lia) ltac:(lia) Hinv HM' HA Eh0 He (or_intror Nee) Hfc). }
  (* gz_error(state, Z_BUF_ERROR, "unexpected end of file"), which returns to GSK_ER *)
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (Hs : g_size g <> 0) by (destruct Ehow as [E|(_ & _ & S)]; [rewrite Ehg in E; unfold GZIP, LOOK in E; lia| exact S]).
  destruct (F1 Hs) as (pi & Epi & Einp).
  destruct (F2 (conj Hs (or_introl Hm))) as (po' & Epo' & Eoutp).
  destruct (Hz1 Hs) as (iz & Ezi).
  pose proof Hmem as (_ & Hou & _ & Hpath & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hs) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hs Hdisj) as HOdisj.
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    pose proof (R _ (in_gzfp_owned addr dblocks iblocks g _ (in_fp addr _ _ (in_owned_msg dblocks iblocks g p bs E))))
      as R1.
    cbn [fst snd] in R1. unfold zlen in R1. lia. }
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz). lia. }
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
    by (intros N; exfalso; exact (N Eain)).
  unfold head_cells in GH. rewrite Eh0, Ehg, Ee0 in GH.
  pose proof Hzs as Hzs0. rewrite Eain in Hzs0. unfold GZ_OFF_STRM in Hzs0.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (gsk_end_err RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact LOW' | exact INA | exact FR | exact STK | exact GH | exact Hzs0 | exact He | exact MI | lia ]. }
  intros c2 HA2x.
  destruct (ASTA_unpack RT Σ' _ _ c2 HA2x) as (ms2 & -> & HA2). clear HA2x.
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GSK_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start (g_skip g) (g_how g) (g_eof g) (g_past g) rst pad0 pad1
                ltac:(unfold in_int, Z_BUF_ERROR; lia) Ok18
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Ok25 Hpin Hlen9 HOdisj Hmok Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  eapply implMA_mono.
  { eapply EC.
    - assert (LB1 : (length (rt_live RT Σ') <= length (cl_live c)
                       + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
        by (rewrite <- (Permutation_length HOperm); exact Hbd).
      exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
               (conj Hcl (conj Hcf LB1))))).
    - cbv beta iota. split; [unfold head_cells; rewrite Eh0, Ehg, Ee0; exact GH|].
      split; [exact (conj (proj1 Hpath) Ok24)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (sk_emsg_cstr m MI)|]. split; [exact sk_emsg_ro|].
      split; [vm_compute; intros Hc0'; discriminate Hc0'|]. split; [reflexivity|].
      split; [unfold GSK_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GSK_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact sk_elit|].
      intros _. exists (gz_bytes [0]). split; [exact sk_emsg_slack|].
      split; vm_compute; intros Hc0'; discriminate Hc0'.
    - constructor.
    - rewrite sk_sp'. pose proof Hstk as (_ & _ & Hs3). lia.
    - rewrite sk_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite sk_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite sk_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA2. }
  { intros g2 st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta in LK2.
    destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2' & (Hpost & Haft) & HC'). clear HC.
    unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fcc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
    destruct Hres2 as (Herr' & Hmo' & _ & GH2 & Hmsg2).
    cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite sk_sp' in STK2.
    rewrite ret_pc_even in HC' by (unfold GSK_ER; lia).
    cbv beta.
    destruct Herr' as (h & e' & mg & -> & He' & Hh').
    change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
    assert (Eh : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Eh0]).
    assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
      by (left; reflexivity).
    assert (KPe : keeps bsegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
    { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
        unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
        apply in_or_app. right. apply in_or_app. right. exact Hpn. }
    assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
    { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
      reflexivity. }
    pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
    assert (U2 : u8arr bsegs m2 outp (gz_bytes (b_data (g_out g)))).
    { specialize (Hou (conj Hs (or_introl Hm))).
      apply (GzCall.u8arr_agree bsegs m m2 _ _ Hou).
      eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    assert (ZP2 : rw_cells bsegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
    { rewrite <- Hfile. eapply PGzavailB.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
      rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
    rewrite Hfile in Hz.
    pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hs) as P2.
    pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
    assert (Henv3 : envA Σ2 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -144)) tp lo).
    { assert (LB2 : (length (rt_live RT Σ2) <= length (cl_live c)
                       + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
        by (rewrite <- (Permutation_length P2); exact Hbd2).
      exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
               (conj Hcl2 (conj Hcf2 LB2))))). }
    pose proof (Lmono c st st2 m m2 sp (wz (usp + -144)) [] ERRNO_IV Hfr2 ltac:(rewrite sk_sp'; lia) (fun _ _ => I))
      as Fr2.
    assert (FR2 : rw_cells bsegs m2 (usp + -144)
                    (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
      apply (Labove c st st2 m m2 (wz (usp + -144)) [] yq Hfr2); [rewrite sk_sp'; lia| exact I]. }
    assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                      (PDecomp.pd_ge g h e' mg)).
    { refine (PGzdecompB.gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt
                inp outp start (g_skip g) ni no ti to (g_how g) (g_eof g) (g_past g) rst ao pad0 pad1 p1 p2 Hh' Hfields
                Hmem Hz Hdisj Hrng ZP2 Hm Hs Hsrc KPe U2 _ _).
      - rewrite <- Hfile. exact GH2.
      - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
    assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
    { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
      split; [| split; [exact HA'| exact HA63]].
      apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
      destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
    assert (Her2 : gz_er (Some (PDecomp.pd_ge g h e' mg))).
    { intros g1 E Hm1. injection E as <-.
      exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehg) Hh' Hmo' Hm1). }
    assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
    { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
    subst h.
    set (g2 := PDecomp.pd_ge g 0 e' mg) in *.
    destruct (sk_rel st2 m2 g2 Hgf2 Hm) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
      past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & Hzsb & Hfieldsb & Hmemb & Hzb & Hdisjb & Hrngb & Hfileb &
      Hgokb & HAb & HA63b & Ehwb & Eefb & Epsb & Eskb).
    subst how2 eof2 past2 skip2.
    pose proof Henv3 as (_ & _ & Hlive3 & _).
    assert (INA2 : In (A, 248) (rt_live RT Σ2)).
    { rewrite Hfile. inversion Hlive3 as [|? ? H _]. exact H. }
    destruct (Her2 g2 eq_refl Hm) as (_ & _ & Eain2 & _).
    pose proof Hzsb as Hzsb0. rewrite Eain2 in Hzsb0. unfold GZ_OFF_STRM in Hzsb0.
    unfold head_cells in GHb. change (x_have (g_x g2)) with 0 in GHb.
    (* GSK_ER: skip := 0, past := 1, return 0 *)
    set (g' := set_past 1 (set_skip14 0 g2)).
    assert (Hxg' : x_have (g_x g') <= x_have (g_x g0)) by (change (x_have (g_x g')) with 0; lia).
    eapply (sk_exit Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g2 g' 0 [(A, A + 136)]
              (fun m' => rw_cells bsegs m' A
                           (gz_head 0 nxt2 (x_pos (g_x g2)) (g_mode g2) (g_fd g2) (addr (fst (g_path g2))) (g_size g2)
                              (g_want g2) inp2 outp2 (g_direct g2) (g_how g2) start2 (g_eof g2) 1 (g_level g2)
                              (g_strategy g2) rst2 0 (g_seek g2) (g_err g2) (msg_addr addr g2) (pad0_14 g2 pad02) pad12))
              FF2 fcc2 _ cf2 Henv3 (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) ART2 ltac:(rewrite FRS2; exact FRS)
              ltac:(rewrite SP2; exact SP0) ltac:(rewrite VS2; exact VS0) ltac:(lia) ltac:(lia)
              (live_keep_trans _ _ _ _ _ _ _ LK
                 (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK2)))
              (sk_stkf m2 _ _ _ _ FR2) mat_stable_true (asta_pin RT Σ2 _ _ cf2 HC')).
    - intros ms <-. eapply evt_mono.
      { eapply (gsk_after_err RT AF);
          first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | (rewrite SP2; exact LOW') | exact INA2 | exact FR2
                | exact STK2 | exact LOS | exact LO | exact SPH | exact HAlo' | exact GHb | exact Hzsb0 | exact MI2
                | lia ]. }
      intros ms (m3 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST3 & GH3 &
                 ZP3 & MU3 & WM3 & MI3).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m3.
      split; [reflexivity|]. split; [exact MU3|]. split; [exact WM3|]. split; [exact MI3|]. split; [exact ST3| exact GH3].
    - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      change (fp_of addr (owned (Some g2))) with (gz_fp addr dblocks iblocks g2) in Hx.
      pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g2) Hx) as X1.
      rewrite <- Hfileb in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I].
    - intros m'' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m'' _ lo ART2 ltac:(rewrite SP2; exact LOW') MU' WM').
      apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
      split; [exact INA2| lia].
    - intros m3 GH3 MU3 WM3 MI3.
      eapply (sk_rel_move st2 m2 m3 g2 g' nxt2 nxt2 inp2 outp2 start2 (g_skip g2) 0 ni2 no2 ti2 to2 (g_how g2) (g_eof g2)
                (g_past g2) 1 rst2 ao2 pad02 pad12 p12 p22 Hzsb Hfieldsb Hmemb Hzb Hdisjb Hrngb Hfileb Her2 Hm HAb HA63b
                MU3 WM3);
        [ (unfold g', head_cells;
           change (msg_addr addr (set_past 1 (set_skip14 0 g2))) with (msg_addr addr g2);
           change (pad0_14 (set_past 1 (set_skip14 0 g2)) pad02) with (pad0_14 g2 pad02);
           cbn [set_past set_skip14 set_skip set_seek g_x g_mode g_fd g_path g_size g_want g_direct g_how g_eof g_past
                g_level g_strategy g_skip g_seek g_err x_have x_pos];
           change (x_have (g_x g2)) with 0; exact GH3)
        | (apply (sk_past_fields addr (set_skip14 0 g2) inp2 outp2 nxt2 start2 0 ni2 no2 (g_how g2) (g_eof g2)
                    (g_past g2) rst2 ao2); [| exact Hm];
           exact (sk_skip14_fields addr g2 0 inp2 outp2 nxt2 start2 (g_skip g2) ni2 no2 (g_how g2) (g_eof g2) (g_past g2)
                    rst2 ao2 Hfieldsb))
        | reflexivity ..
        | (apply sk_past_ok; apply sk_skip14_ok; [exact Hgokb| lia]) ].
    - apply sk_past_er. apply sk_skip14_er. exact Her2.
    - exact Hm.
    - intros g1 E _. injection E as <-. exact (Hrok2 g2 eq_refl Hm).
    - reflexivity.
    - split; [exact Ef|]. split; [exact Hp1|]. split; [cbn; lia|].
      split; [cbn; change (x_pos (g_x g2)) with (x_pos (g_x g)); lia| exact Hxg'].
    - left; reflexivity.
    - intros _; reflexivity.
    - intros _ E; exact (Hsz E).
    - exact Hfc2. }
Qed.

(** The head with nothing in out (x.have = 0), any fuel: the end of the input ([sk_loop_eof]), or gz_fetch by its
    contract (once: on the empty file it produces nothing, and its 0 comes with eof set), then -1, or the head again
    at the end of the input (PGzungetcOkB's [uA_loop0] at gz_skip). *)
Lemma sk_loop0 : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= skip_cr -> (lvs + lv_of FGz_fetch + lv_of FGz_error <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  x_have (g_x g) = 0 -> g_skip g <> 0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st skQ cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HFD HA Eh0 Hsk Hfc.
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
  2: { exact (sk_loop_eof n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
                cf ltac:(lia) ltac:(lia) Hinv HM' HFD HA Eh0 He Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & Hfile & _ & _ & _ & Ehw & Eef & Eps & Esk).
  subst how eof past skip.
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  unfold head_cells in GH. rewrite Eh0, He0 in GH.
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  apply skm_fetch; [exact Eh0| exact He0|].
  (* to gz_fetch's call *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
  { intros ms <-. eapply (gsk_tofetch RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HAlo' | exact LOS | exact LO | exact SPH | exact ART'
            | exact LOW' | exact INA | exact GH | exact MI | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & (a1' & ->) & HA1). clear HA1x.
  pose proof (FETCHAE g A Eh0) as FC. unfold call_contract_A in FC. rewrite Hpcf in FC.
  eapply implMA_mono.
  { eapply FC.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgf| reflexivity]|]; split; [exact Hm|]; split; [exact Her| exact Hrok]|].
      exact (sk_eca _ _ _ _ _ _ (proj1 Henv)).
    - constructor.
    - rewrite sk_sp'. pose proof Hstk as (_ & Hs2 & _). lia.
    - rewrite sk_sp'. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PM' mo' HFD).
    - exact (pin_mat_stable PM' mo' HM').
    - exact ART'.
    - unfold call_ok. rewrite sk_sp'. split; [exact STK|]. split; [exact LOW'|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite sk_sp', (rt_ceil_vsh RT Σ Σ' VS0). lia.
    - rewrite FRS. lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [g1 r1] st2 cf2 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd] in LK2 |- *.
  destruct (ASTA_unpack RT Σ2 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]] [Heofr _]].
  cbn [fst snd] in Ee0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1, Heofr, Henv2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite sk_sp' in STK2.
  rewrite ret_pc_even in HC' by (unfold GSK_FR; lia).
  rewrite gzw_wz in Ee0. subst e0.
  assert (FR2 : rw_cells bsegs m2 (usp + -144)
                  (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c st st2 m m2 (wz (usp + -144)) ERRNO_IV yq Hfr2); [rewrite sk_sp'; lia| apply sk_out_errno; lia]. }
  pose proof (sk_stkf m2 _ _ _ _ FR2) as STKf2.
  pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5).
  assert (Hpos1' : skpos g1).
  { split; [rewrite P5; exact Ef|]. split; [rewrite P1; exact Hp1|]. split; [rewrite P3; exact Hs0|].
    split; [rewrite P1, P3; exact Hp2| rewrite P4; exact Hxh]. }
  assert (Hinv2 : r1 = 0 -> skinv (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch) Σ2 st2 m2 g1 j b8 b16 b24).
  { intros Er0. refine (conj Henv2 (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -144)) ERRNO_IV ERRNO_IV Hfr2
                                                               ltac:(rewrite sk_sp'; lia) (fun x H => H)))
             (conj FR2 (conj Hgf2 (conj Her1 (conj Hm1 (conj Hrok1 (conj ART2 (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj Hpos1' _))))))))))))))).
    - rewrite FRS2. exact FRS.
    - rewrite SP2. exact SP0.
    - rewrite VS2. exact VS0.
    - lia.
    - lia.
    - exact (live_keep_trans _ _ _ _ _ _ _ LK LK2).
    - intros _. destruct Hlr1 as [Hl0 _]. exact (Hl0 Er0). }
  destruct (sk_rel st2 m2 g1 Hgf2 Hm1) as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 &
    past2 & rst2 & ao2 & pad02 & pad12 & p12 & p22 & GHb & _ & _ & _ & _ & _ & _ & Hfileb & Hgokb & _ & _ & _ & _ & _
    & Eskb).
  subst skip2.
  pose proof Henv2 as (_ & _ & Hlive2 & _).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)).
  { rewrite Hfileb. inversion Hlive2 as [|? ? H _]. exact H. }
  unfold head_cells in GHb. rewrite P4, Eh0 in GHb.
  pose proof Hgokb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hskr & _).
  destruct Hr as [Er|Er]; subst r1.
  - (* 0: the skip test, then the head again, now at the end of the input *)
    replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity.
    replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; exact Hsk).
    cbv iota.
    assert (Eh1 : x_have (g_x g1) = 0) by (rewrite P4; exact Eh0).
    assert (Heof1 : g_eof g1 <> 0) by (rewrite (Heofr eq_refl); lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    { intros ms <-. eapply evt_cut.
      { eapply gsk_fr_0; exact MI2. }
      intros ms ->.
      eapply (gsk_test_loop RT AF);
        first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | (rewrite SP2; exact LOW') | exact INA2 | exact LO
              | exact SPH | exact LOS | exact HAlo' | exact GHb | exact MI2 | (rewrite P3; exact Hsk) | lia ]. }
    intros c3 HA3x.
    destruct (ASTA_unpack RT Σ2 _ _ c3 HA3x) as (ms3 & (a03 & a13 & ->) & HA3). clear HA3x.
    exact (sk_loop_eof n (crs + cr_of FGz_fetch) (lvs + lv_of FGz_fetch)%nat Σ2 (fun _ => True) (cfg_model cf2) g1 st2
             m2 j b8 b16 b24 (wz GSK_FR) v0 v1 v2 a03 a13 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 FF2 fc2 c3
             ltac:(lia) ltac:(lia) (Hinv2 eq_refl) mat_stable_true fdfs_only_true HA3 Eh1 Heof1 Hfc2).
  - (* -1 with nothing pending: return -1 *)
    replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4, Eh0; reflexivity).
    cbv iota.
    eapply (sk_exit Σ2 (fun _ => True) (cfg_model cf2) st2 m2 g1 g1 (-1) [] (fun _ => True) FF2 fc2 _ cf2 Henv2
              (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st2 m m2 sp (wz (usp + -144)) ERRNO_IV ERRNO_IV Hfr2
                                             ltac:(rewrite sk_sp'; lia) (fun x H => H)))
              ART2 ltac:(rewrite FRS2; exact FRS) ltac:(rewrite SP2; exact SP0) ltac:(rewrite VS2; exact VS0)
              ltac:(lia) ltac:(lia) (live_keep_trans _ _ _ _ _ _ _ LK LK2) STKf2 mat_stable_true
              (asta_pin RT Σ2 _ _ cf2 HC')).
    + intros ms <-. eapply evt_mono.
      { eapply (gsk_fr_m1 RT AF);
          first [ exact HA0 | exact HA8 | exact HAh | exact ART2 | (rewrite SP2; exact LOW') | exact INA2 | exact FR2
                | exact STK2 | exact LO | exact SPH | exact LOS | exact HAlo' | exact GHb | exact MI2 | lia ]. }
      intros ms (t0' & t1' & t2' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST3).
      exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m2.
      split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact MI2|].
      split; [exact ST3| exact I].
    + intros x _. exact I.
    + intros m'' MU' WM'. apply (ART_of_munch RT AF Σ2 m2 m'' [] lo ART2 ltac:(rewrite SP2; exact LOW') MU' WM').
      apply wclient_nil.
    + intros m' _ MU' WM' _.
      assert (KEEP : keeps bsegs (fp_of addr (owned (Some g1))) m2 m').
      { apply (disj_all_keeps bsegs [] _ m2 m' MU' WM'). unfold disj_all. apply Forall_forall. intros iv _.
        cbv beta. cbn [disjoint_from]. exact I. }
      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st2 st2 m2 m' _ g1 Hgf2
               (proj1 (pf_api_read g1 Her1 Hm1 g1 eq_refl)) KEEP).
    + exact Her1.
    + exact Hm1.
    + exact Hrok1.
    + reflexivity.
    + exact Hpos1'.
    + right; reflexivity.
    + intros E; discriminate E.
    + intros E; discriminate E.
    + exact Hfc2.
Qed.

(** Writes inside gz_skip's frame and what the handle owns, with the runtime state kept: the invariant for the new
    handle (PGzungetcOkB's [uA_inv_write]). *)
Lemma sk_inv_write : forall (crs : Z) (lvs : nat) (Σ' : rts RT) (st : St) (m m' : mem) (g g' : G) (W : list (Z * Z))
    (j : list byte) (b8 b16 b24 : word),
  skinv crs lvs Σ' st m g j b8 b16 b24 -> stk bsegs m (usp + -144) usp ->
  munch W m m' -> sub_fp W ((lo, usp) :: fp_of addr (owned (Some g))) -> wmono bsegs m m' -> mem_inv bsegs m' ->
  (forall m'', munch W m m'' -> wmono bsegs m m'' -> ART RT Σ' m'') ->
  rw_cells bsegs m' (usp + -144) (gsk_frame j b8 b16 b24 (wz SHB) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  owned (Some g') = owned (Some g) -> skfrom g' ->
  skinv crs lvs Σ' st m' g' j b8 b16 b24.
Proof.
  intros crs lvs Σ' st m m' g g' W j b8 b16 b24 Hinv STKf MU Hsub WM MI AMW FR' Hgf' Her' Hm' Hrok' Eo Hfrom'.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof HenvE as (HenvE0 & _).
  destruct Hinv as (Henv & Hfr & _ & _ & _ & _ & _ & ART' & FRS & SP0 & VS0 & CR & LV & LK & _).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lpop c st m (owned (Some g)) sp (wz (usp + -144)) tp lo sE mE (owned (Some g0)) Henv0 HenvE0
                ltac:(rewrite sk_sp'; lia) ltac:(rewrite sk_sp'; exact STKf)) as Henvsp.
  destruct (Lown c st m m' (owned (Some g)) sp tp lo Henvsp (munch_weaken _ _ _ _ Hsub MU) WM MI) as [Henv1 Hfr1].
  assert (Henv2 : env c st m' (owned (Some g)) (wz (usp + -144)) tp lo).
  { apply (Lpush c st m' m' (owned (Some g)) sp (wz (usp + -144)) tp lo Henv1); [rewrite sk_sp'; lia| | | exact MI].
    - apply munch_refl.
    - apply wmono_refl. }
  rewrite <- Eo in Henv2, Hlive, Hbd, LK.
  refine (conj _ (conj (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I)))
            (conj FR' (conj Hgf' (conj Her' (conj Hm' (conj Hrok'
            (conj (AMW m' MU WM) (conj FRS (conj SP0 (conj VS0 (conj CR (conj LV (conj LK Hfrom')))))))))))))).
  split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
Qed.

(** The head with a skip pending, any fuel: bytes in out are skipped (then the return, or the head again with
    nothing in out: [sk_loop0]); nothing in out: [sk_loop0] (PGzungetcOkB's [uA_loop] at gz_skip). *)
Lemma sk_loop : forall n (crs : Z) (lvs : nat) (Σ' : rts RT) (PM' : Model -> Prop) (mo' : Model) (g : G) (st : St)
    (m : mem) (j : list byte) (b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (cf : config),
  crs + cr_of FGz_fetch + cr_of FGz_error <= skip_cr -> (lvs + lv_of FGz_fetch + lv_of FGz_error <= skip_lv)%nat ->
  skinv crs lvs Σ' st m g j b8 b16 b24 -> mat_stable PM' -> fdfs_only PM' ->
  ASTA RT Σ' (pin PM' mo')
    (eq (MS (SKRR xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GSK_L) fc None m (seg_rom bsegs))) cf ->
  g_skip g <> 0 -> frm0 fc ->
  implMA (gz_skip_loop gops gfuel n g) st skQ cf.
Proof.
  intros n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
         Hb1 Hb2 Hinv HM' HFD HA Hsk Hfc.
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Nh0].
  { exact (sk_loop0 n crs lvs Σ' PM' mo' g st m j b8 b16 b24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc cf
             Hb1 Hb2 Hinv HM' HFD HA Eh0 Hsk Hfc). }
  destruct n as [|n].
  { cbn [gz_skip_loop]. rewrite gunr_munr. apply implMA_unr. }
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & ART' & FRS & SP0 & VS0 & CR & LV & LK & Hfrom).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite sk_sp' in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (sk_stkf m _ _ _ _ FR) as STKf.
  assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite SP0; exact LOW).
  destruct (sk_rel st m g Hgf Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao &
    pad0 & pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA' & HA63 & Ehw & Eef & Eps
    & Esk).
  subst how eof past skip.
  destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & _ & _ & _ & _ & _ &
                      Ok23 & _).
  pose proof Hfrom as ((Ef & Hp1 & Hs0 & Hp2 & Hxh) & Hsz).
  specialize (Hhv Nh0).
  assert (Hs : g_size g <> 0) by lia.
  pose proof Hfields as (F1 & F2 & F3 & _).
  destruct (F2 (conj Hs (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Enx : nxt = outp + x_next (g_x g)) by exact (F3 (conj Hs (or_introl Hm)) (fun _ => Nh0)).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hs| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng.
  assert (Hzo : zlen (b_data (g_out g)) = 2 * g_size g).
  { rewrite (Ok23 (conj Hs (or_introl Hm))), Hm. reflexivity. }
  assert (INA : In (A, 248) (rt_live RT Σ')).
  { inversion Hlive as [|? ? H _]. cbn [fst snd] in H. rewrite <- Hfile in H. exact H. }
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  unfold POS_MAX in Ok3, Hpos0.
  assert (Hh0 : 0 <= x_have (g_x g)) by lia.
  destruct (sk_k_range g Nh0 Hsk Hh0 Hs0) as [Hk1 Hk2].
  assert (Hok' : gz_ok (gz_skip_have g))
    by (apply sk_have_ok; [exact Hgok| exact Her| exact Hm| exact Nh0| exact Hsk| unfold POS_MAX; lia]).
  assert (Her' : gz_er (Some (gz_skip_have g)))
    by (apply sk_have_er; [exact Her| exact Hm| exact Nh0| exact Hsk| exact Hh0| exact Hs0]).
  assert (Hf' : gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no (g_how g)
                  (g_eof g) (g_past g) rst ao)
    by exact (sk_have_fields addr g inp outp nxt start (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hm
                Nh0 Hsk Hh0 Hs0).
  assert (Hxh' : x_have (g_x (gz_skip_have g)) <= x_have (g_x g0))
    by (change (x_have (g_x (gz_skip_have g))) with (x_have (g_x g) - sk_k g); lia).
  assert (Hfrom' : skfrom (gz_skip_have g)).
  { rewrite sk_have_eq. split; [| cbn; exact Hsz].
    split; [exact Ef|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [cbn; lia| exact Hxh']. }
  unfold head_cells in GH.
  (* the handle after the step over [k] bytes, from the head the walks leave *)
  assert (HMV : forall (m1 : mem) k hv' sk', sk_k g = k -> x_have (g_x g) - k = hv' -> g_skip g - k = sk' ->
            munch [(A, A + 136)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
            rw_cells bsegs m1 A
              (gz_head hv' (nxt + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g)
                 (g_want g) inp outp (g_direct g) (g_how g) start (g_eof g) (g_past g) (g_level g) (g_strategy g) rst sk'
                 (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
            gzh st m1 A (Some (gz_skip_have g))).
  { intros m1 k hv' sk' Ek Ehv Esk' MU1 WM1 MI1 GH1. subst k hv' sk'.
    eapply (sk_rel_move st m m1 g (gz_skip_have g) nxt (nxt + sk_k g) inp outp start (g_skip g) (g_skip g - sk_k g) ni no
              ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao pad0 pad1 p1 p2 Hzs Hfields Hmem Hz Hdisj Hrng Hfile
              Her Hm HA' HA63 MU1 WM1);
      [ (rewrite sk_have_eq; unfold head_cells;
         change (msg_addr addr (set_skip14 (g_skip g - sk_k g) (sk_upd g (sk_k g)))) with (msg_addr addr g);
         change (pad0_14 (set_skip14 (g_skip g - sk_k g) (sk_upd g (sk_k g))) pad0) with (pad0_14 g pad0);
         cbn [sk_upd set_skip14 set_skip set_seek set_pos set_xnext set_have set_x g_x g_mode g_fd g_path g_size
              g_want g_direct g_how g_eof g_past g_level g_strategy g_skip g_seek g_err x_have x_pos x_next];
         exact GH1)
      | exact Hf'
      | reflexivity ..
      | exact Hok' ]. }
  assert (Hsub : sub_fp [(A, A + 136)] ((lo, usp) :: fp_of addr (owned (Some g)))).
  { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx) as X1.
    rewrite <- Hfile in X1. unfold GZ_STATE_SIZE in X1. split; [lia| exact I]. }
  assert (AMW : forall m'', munch [(A, A + 136)] m m'' -> wmono bsegs m m'' -> ART RT Σ' m'').
  { intros m'' MU' WM'. apply (ART_of_munch RT AF Σ' m m'' _ lo ART' LOW' MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia]. }
  assert (Hrok' : rd_ok rd_eof (Some (gz_skip_have g)) st).
  { intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm). }
  apply skm_have; [exact Nh0| |].
  - (* nothing left to skip: the return *)
    intros E0. change (g_skip g - sk_k g = 0) in E0.
    assert (Ek : sk_k g = g_skip g) by lia.
    assert (Hle : g_skip g <= x_have (g_x g)).
    { unfold sk_k in Ek. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    eapply (sk_exit Σ' PM' mo' st m g (gz_skip_have g) 0 [(A, A + 136)]
              (fun m' => rw_cells bsegs m' A
                           (gz_head (x_have (g_x g) - g_skip g) (nxt + g_skip g) (x_pos (g_x g) + g_skip g) (g_mode g)
                              (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) (g_how g) start
                              (g_eof g) (g_past g) (g_level g) (g_strategy g) rst 0 (g_seek g) (g_err g)
                              (msg_addr addr g) (pad0_14 g pad0) pad1))
              F fc _ cf Henv Hfr ART' FRS SP0 VS0 ltac:(lia) ltac:(lia) LK STKf HM' HA).
    + intros ms <-. eapply evt_mono.
      { eapply (gsk_have_done RT AF);
          first [ exact HA0 | exact HA8 | exact HAh | exact ART' | exact LOW' | exact INA | exact FR | exact STK
                | exact LOS | exact LO | exact SPH | exact HAlo' | exact GH | exact MI | lia ]. }
      intros ms (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & ST1 & GH1 &
                 MU1 & WM1 & MI1).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m1.
      split; [reflexivity|]. split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1| exact GH1].
    + exact Hsub.
    + exact AMW.
    + intros m1 GH1 MU1 WM1 MI1.
      exact (HMV m1 (g_skip g) (x_have (g_x g) - g_skip g) 0 Ek eq_refl ltac:(lia) MU1 WM1 MI1 GH1).
    + exact Her'.
    + rewrite sk_have_eq. exact Hm.
    + exact Hrok'.
    + reflexivity.
    + exact (proj1 Hfrom').
    + left; reflexivity.
    + intros _. rewrite sk_have_eq. cbn. lia.
    + intros _ E. rewrite sk_have_eq. exact (Hsz E).
    + exact Hfc.
  - (* some left: all of out skipped, the head again with nothing in out *)
    intros N0. change (g_skip g - sk_k g <> 0) in N0.
    assert (Ek : sk_k g = x_have (g_x g)).
    { unfold sk_k in *. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. }
    assert (Hlt : x_have (g_x g) < g_skip g) by lia.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' PM' mo' _ _ cf HM' HA).
    { intros ms <-. eapply (gsk_have_more RT AF);
        first [ exact HA0 | exact HA8 | exact HAh | exact ART' | exact LOW' | exact INA | exact FR | exact STK
              | exact LOS | exact LO | exact SPH | exact HAlo' | exact GH | exact MI | lia ]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ' _ _ c1 HA1x) as (ms1 & HL & HA1). clear HA1x.
    destruct HL as (m1 & a0' & a1' & a2' & a3' & a4' & -> & FR1 & ST1 & GH1 & MU1 & WM1 & MI1).
    pose proof (HMV m1 (x_have (g_x g)) 0 (g_skip g - x_have (g_x g)) Ek ltac:(lia) eq_refl MU1 WM1 MI1 GH1) as Hgf1.
    assert (Hinv1 : skinv crs lvs Σ' st m1 (gz_skip_have g) j b8 b16 b24).
    { eapply (sk_inv_write crs lvs Σ' st m m1 g (gz_skip_have g) [(A, A + 136)] j b8 b16 b24 Hinv STKf MU1 Hsub WM1 MI1
                AMW FR1 Hgf1 Her' ltac:(rewrite sk_have_eq; exact Hm) Hrok' eq_refl Hfrom'). }
    exact (sk_loop0 n crs lvs Σ' PM' mo' (gz_skip_have g) st m1 j b8 b16 b24 xra t0 t1 t2 a0' a1' a2' a3' a4' a5 a6 a7
             t3 t4 t5 t6 F fc c1 Hb1 Hb2 Hinv1 HM' HFD HA1
             ltac:(rewrite sk_have_eq; cbn; rewrite Ek; lia) ltac:(rewrite sk_have_eq; cbn; lia) Hfc).
Qed.

(** gz_skip from its entry: the frame, then the loop with the whole budget. *)
Lemma sk_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GSK mE)) cf ->
  implMA (gz_skip gops gfuel g0) sE skQ cf.
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  pose proof sk_facts as (LOS & LO & SPH & USP16 & LOW & LRT & HA0 & HAh).
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hl2).
  pose proof Hlaws as (Lmi & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lmono & _).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI0. pose proof HcallE as (ST0 & _).
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  unfold gz_skip.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply (gsk_entry RT AF);
      first [ exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0 | exact SPH
            | exact LOS | exact HAlo' | exact (af_client_consts RT AF Σ mE HartE) | exact MI0 | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (m1 & u0 & u1 & u2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & b8 & b16 & b24 & j & -> &
               FR1 & STK1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  destruct (sk_push m1 MU1 WM1 MI1) as (Henv1 & ART1 & Fr1 & Hgf1).
  assert (INV1 : skinv 0 0%nat Σ sE m1 g0 j b8 b16 b24).
  { unfold skinv. split; [exact Henv1|].
    split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I))|]. split; [exact FR1|]. split; [exact Hgf1|].
    split; [exact Her0|]. split; [exact Hm0|]. split; [exact Hrok0|]. split; [exact ART1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    split; [apply live_keep_refl|].
    split; [| intros E; exact E]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia| lia]. }
  exact (sk_loop gfuel 0 0%nat Σ PMc mo0 g0 sE m1 j b8 b16 b24 ra u0 u1 u2 d0 d1 d2 d3 d4 d5 d6 d7 u3 u4 u5 u6 F fc c1
           ltac:(lia) ltac:(lia) INV1 Hms Hfd HA1 ltac:(lia) Hfc).
Qed.

End Paths.

(** gz_skip's statement on the both image, at its entry [GSK] with the section's budget. *)
Theorem gz_skip_okB :
  gz_skip_stmtB gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT
    nstep GSK skip_stack skip_fk skip_cr skip_lv.
Proof.
  unfold gz_skip_stmtB, call_contract_A. intros g file Hsk Hpos.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply implMA_mono.
  { eapply (sk_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ);
      first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hsk | exact Hpos | exact HA8 | exact HAlo
            | exact Hfd | exact Hms | exact Hfc | exact HA ]. }
  intros r s' c' HQ. exact HQ.
Qed.

End Main.
