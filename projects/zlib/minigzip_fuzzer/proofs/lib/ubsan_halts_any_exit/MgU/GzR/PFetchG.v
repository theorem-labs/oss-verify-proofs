(** MgU.GzR.PFetchG at zlib 1.4 (      , 2026-11-12): the plain 1.4 GzR/PFetchG of union u6 (S6's; its header is
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    kept below) RE-FITTED to MU's code, minigzip's UBSan image, over MgU.GzR.RFetch / RFetchG:
    - gz_fetch's frame is 32 bytes (8 free, s1, s0, ra; s0 = the state, s1 = 2; s2 .. s11 are the caller's all
      through), the result is in a1, and there are two returns ([RFetch.PC_GFT_RET]: a0 = a1; [PC_GFT_RET0]: 0):
      [pfg_m_ret] / [pfg_m_ret0] step them, [pfg_fin] states the post once;
    - COPY calls gz_load OUT OF LINE (the plain 1.4 image has it inlined): its 64-byte frame sits under gz_fetch's
      while it runs ([cinv] holds both), __errno_location is [RLoad.gzl_errno_loc], and the two good ends
      ([gfg_copy_full], [gfg_copy_eof]) pop both frames and return from gz_fetch ([pfc_fin]); the error end pops
      gz_load's frame and goes through [PC_GFT_RET];
    - the errno laws are GzU/UErrno14's, with [errno_ptr_lawU] (UBSan checks __errno_location's result) and
      [LALIGN] (UBSan checks the state pointer: the segments take [A mod 8 = 0]).
    The statement [PFetchGS.gz_fetch_stmtG14] is the plain one over [usegs] / [gzio_pc_u]. *)

(** * GzR.PFetchG — gz_fetch's contract on a GZP of any content at zlib 1.4, plain image
      (             S6, 2026-11-12: the 1.4 text;        's 1.3.1 text of 2026-11-02 re-fitted)

    [GzR.PFetchGS.gz_fetch_stmtG14] on minigzip's image, from the 1.4 segments ([GzR.RFetch]: entry, the head at LOOK
    and at GZIP, the returns from gz_look and gz_decomp, the loop test; [GzR.RFetchG]: the COPY arm, gz_load inlined),
    the callees' contracts ([GzReadContractsG.gz_look_stmtG]; [PDecompGS.gz_decomp_half14] at user = false;
    [GzReadCallsG.read_spec], [strerror_spec]; [GzContracts.gz_error_stmt]), [GzEnvLaws]' laws and [GzP.GzErrno14]'s
    three errno laws (1.4's gz_load clears errno through __errno_location before its loop and reads it back through
    the cell after a failed read; __errno_location's two instructions are walked here).
    - [finv]: the state at the loop head (the frame pushed, the handle at [A], x.have = 0 to go round);
    - [pfg_ret]: a return from gz_fetch with a handle the post accepts;
    - [pfg_test]: the loop test after gz_look or gz_decomp;
    - [pfg_arm_look], [pfg_arm_gzip], [pfg_arm_copy]: one round by [how]; COPY is gz_load into [out] ([pfc_loop]),
      read's error arm included ([pfc_err_arm]);
    - [pfg_loop]: the loop, by its fuel; [gz_fetch_okG14]: the contract. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image
  ZBridge ITree ITreeLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls
  GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLoad RLook RDecompG RFetch PAvail
  GzReadContractsG GzReadCallsG RAvail RAvailG PAvailGL PAvailG RFetchG PFetchGM PFetchGR PFetchGS PFetch.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require PDecompGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzCompU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma same_posG_trans : forall {ptr DS IS : Type} (g1 g2 g3 : gzst ptr DS IS),
  same_posG g1 g2 -> same_posG g2 g3 -> same_posG g1 g3.
Proof.
  intros ptr DS IS g1 g2 g3 (E1 & E2 & E3 & E4) (F1 & F2 & F3 & F4).
  split; [congruence| split; [congruence| split; congruence]].
Qed.

Lemma set_eof_same : forall {ptr DS IS : Type} (g : gzst ptr DS IS), set_eof (g_eof g) g = g.
Proof. intros ptr DS IS g. destruct g. reflexivity. Qed.

(** 1.4's gz_load clears [again] first; on a read handle it is 0 already ([er_rd]'s last clause). *)
Lemma set_again_same : forall {ptr DS IS : Type} (g : gzst ptr DS IS), g_again g = 0 -> set_again 0 g = g.
Proof. intros ptr DS IS g H. destruct g. cbn in H. subst. reflexivity. Qed.

Lemma pfg_er_again : forall {ptr DS IS : Type} (g : gzst ptr DS IS), er_rd g -> g_mode g = GZ_READ -> g_again g = 0.
Proof.
  intros ptr DS IS g H Hm.
  destruct (H Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact E.
Qed.

Lemma set_have_same : forall {ptr DS IS : Type} (g : gzst ptr DS IS) h, x_have (g_x g) = h -> set_have h g = g.
Proof.
  intros ptr DS IS g h H.
  destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy reset
                 skip seek err msg strm].
  cbn in H. subst. reflexivity.
Qed.

Lemma self_set_have : forall {ptr DS IS : Type} (g : gzst ptr DS IS) h, g_self (set_have h g) = g_self g.
Proof. intros ptr DS IS g h. reflexivity. Qed.

(** The COPY arm's handle after a read that failed at once (nothing read): gz_error's error and message on [g],
    [out] as it was ([PFetchGM.gerro] at x.have = 0). *)
Lemma gerro_fin0 : forall {ptr DS IS : Type} (g : gzst ptr DS IS) e mg,
  set_have 0 (set_outb (b_data (g_out (set_msg mg (set_err e (set_have 0 (set_have 0 g))))))
                       (set_msg mg (set_err e (set_have 0 (set_have 0 g)))))
  = gerro g 0 e mg (b_data (g_out g)).
Proof.
  intros ptr DS IS g e mg.
  destruct g as [self [xh xn xp] mode fd path size want inb [op od] direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* Two model trees of one shape                                              *)
(* ------------------------------------------------------------------------- *)

(** [tsim R t u]: [t] and [u] ask the same nodes in the same order and their leaves are related by [R].  What the
    machine does for [t] it does for [u] ([tsim_impl]).  Used for gz_error, which at zlib 1.4 neither reads nor
    writes x.have: gz_fetch's COPY arm calls it with gz_load's count in x.have, the model with x.have as at entry. *)
Section TSim.
Context {node : Type}.

Fixpoint tsim {A B : Type} (R : A -> B -> Prop) (t : itree node A) (u : itree node B) {struct t} : Prop :=
  match t, u with
  | Ret a, Ret b => R a b
  | Vis n k, Vis n' k' => n = n' /\ forall r, tsim R (k r) (k' r)
  | Pick k, Pick k' => forall bs, tsim R (k bs) (k' bs)
  | _, _ => False
  end.

Lemma tsim_refl : forall {A : Type} (R : A -> A -> Prop) (t : itree node A), (forall a, R a a) -> tsim R t t.
Proof.
  intros A R t HR. induction t as [r|n k IH|k IH]; cbn; [apply HR| split; [reflexivity| exact IH]| exact IH].
Qed.

Lemma tsim_bind : forall {A B A' B' : Type} (R : A -> B -> Prop) (R' : A' -> B' -> Prop) (t : itree node A)
    (u : itree node B) (f : A -> itree node A') (h : B -> itree node B'),
  tsim R t u -> (forall a b, R a b -> tsim R' (f a) (h b)) -> tsim R' (bind node t f) (bind node u h).
Proof.
  intros A B A' B' R R' t. induction t as [r|n k IH|k IH]; intros u f h H Hf; destruct u as [r'|n' k'|k'];
    cbn in H |- *; try contradiction.
  - exact (Hf _ _ H).
  - destruct H as [E H]. split; [exact E|]. intros rsp. apply IH; [exact (H rsp)| exact Hf].
  - intros bs. apply IH; [exact (H bs)| exact Hf].
Qed.

Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.

Lemma tsim_impl : forall {A B : Type} (R : A -> B -> Prop) (t : itree node A) (u : itree node B)
    (Q : A -> machine_state -> Prop) (Q' : B -> machine_state -> Prop) ms,
  tsim R t u -> impl segs at_node t Q ms -> (forall a b ms', R a b -> Q a ms' -> Q' b ms') ->
  impl segs at_node u Q' ms.
Proof.
  intros A B R t. induction t as [r|n k IH|k IH]; intros u Q Q' ms H Hi HQ; destruct u as [r'|n' k'|k'];
    cbn in H, Hi |- *; try contradiction.
  - eapply evt_mono; [exact Hi|]. intros ms' Hq. exact (HQ _ _ _ H Hq).
  - destruct H as [E H]. subst n'. eapply evt_mono; [exact Hi|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. exact (IH rsp _ _ _ _ (H rsp) (Hk rsp) HQ).
  - destruct Hi as [bs Hi]. exists bs. exact (IH bs _ _ _ _ (H bs) Hi HQ).
Qed.

End TSim.

(* ------------------------------------------------------------------------- *)
(* The machine: gz_fetch's two returns on MU                                 *)
(* ------------------------------------------------------------------------- *)

(** MgU.GzR.RFetch's [gft_ret] / [gft_ret0] give the memory after the return as some [m'] the frame's release left;
    the post below needs it AS IT IS (nothing is stored on the way out), so the two returns are stepped here with
    the memory named (the plain text has RFetchG's [gfg_ret] in this form). *)
Section RetM.
Variables (lo : Z) (gp tp : word).

(** At [PC_GFT_RET] with a1 = [v]: a0 := a1, ra / s0 / s1 back, the 32-byte frame popped, the return. *)
Lemma pfg_m_ret : forall (v : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 s0' s1' a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom usegs)
               /\ stk usegs m lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' a0 (wz v) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. unfold PC_GFT_RET.
  (* mv a0,a1; ld ra / s0 / s1; add sp,sp,32; ret *)
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

(** At [PC_GFT_RET0]: a0 := 0, ra / s0 / s1 back, the frame popped, the return. *)
Lemma pfg_m_ret0 : forall (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom usegs)
               /\ stk usegs m lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GFT_RET0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. unfold PC_GFT_RET0.
  (* li a0,0; ld ra / s0 / s1; add sp,sp,32; ret *)
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

End RetM.


Section FetchG.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variables (read_stack strerror_stack : Z).
(** MU: gz_fetch's frame is 32 bytes; gz_load's 64 under it (COPY) puts read, strerror and gz_error 96 below. *)
Hypothesis Hsf96 : 96 <= stack_of FGz_fetch.
Hypothesis Hsl : 32 + stack_of FGz_look <= stack_of FGz_fetch.
Hypothesis Hsd : 32 + stack_of FGz_decomp <= stack_of FGz_fetch.
Hypothesis Hsr : 96 + read_stack <= stack_of FGz_fetch.
Hypothesis Hss : 96 + strerror_stack <= stack_of FGz_fetch.
Hypothesis Hsg : 96 + stack_of FGz_error <= stack_of FGz_fetch.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63.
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
Variable errno_at : St -> mem -> Z -> Prop.
Hypothesis READ : read_spec usegs gops read_stack addr env frame client rd_file errno_at.
(** 1.4 (the errno laws of [GzP.GzErrno14], as [GzR.PAvailG] takes them): errno's cell exists, apart from the stack
    and the handle; a store into it keeps [env]; a contract's [errno_at] is its word. *)
Hypothesis law_errno_cell : errno_cell_lawU addr env.
Hypothesis law_errno : errno_write_lawU addr env frame.
Hypothesis law_errno_at : errno_at_lawU env errno_at.
(** MU: UBSan checks __errno_location's result (nonnull, 4-aligned) and the state pointer (owned, so 16-aligned). *)
Hypothesis law_errno_ptr : errno_ptr_lawU env.
Hypothesis LALIGN : law_owned_align addr env.
Hypothesis STRERR : strerror_spec usegs gops strerror_stack env frame.
Hypothesis GZERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
(** A call keeps the fd reading its file. *)
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.
Hypothesis LOOKC :
  gz_look_stmtG usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_file.
(** gz_decomp's contract at zlib 1.4 ([GzR.PDecompGS]), the half gz_fetch calls: its destination is [out]. *)
Hypothesis DECOMPC :
  PDecompGS.gz_decomp_half14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
    env frame client rd_file false.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rresG := (rd_resG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rliveG := (rd_liveG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(** A read handle's head in [RLook.glk_hd]'s form (junk and again as words), its z_stream head and the rest of
    [gz_rel], with [how] / [eof] as the model has them. *)
Lemma pfg_rel_rd : forall (s : St) (m : mem) file (g : G),
  gzh s m file (Some g) -> g_mode g = GZ_READ ->
  exists nxt inp outp start skip ni no ti to past rst ao pad0 pad1 p1 p2,
    rw_cells usegs m file
      (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
              inp outp (g_direct g) (g_junk g) (g_how g) (g_again g) start (g_eof g) past (g_level g) (g_strategy g)
              rst skip (g_err g) (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells usegs m (file + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt start skip ni no (g_how g) (g_eof g) past rst ao
    /\ gz_mem usegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (file + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g) /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ file = addr (g_self g) /\ gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63 /\ (16 <= length pad0)%nat.
Proof.
  intros s m file g [[Hfile Hrel] Hok] Hm. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps). subst how eof.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead)|].
  split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|]. split; [exact Hdisj|].
  split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|]. split; [exact H0|]. split; [exact H1|].
  eapply head_cells_pad0_len; exact Hhead.
Qed.

(** Back: a [glk_hd] whose x.have, junk and again words are a read handle's is that handle's model head. *)
Lemma pfg_head_to : forall (g' : G) (m : mem) Ag hv nxt inp outp start skip how eof past rst pad0 pad1 jk ag,
  g_mode g' = GZ_READ -> (16 <= length pad0)%nat -> x_have (g_x g') = hv -> g_junk g' = jk -> g_again g' = ag ->
  rw_cells usegs m Ag
    (glk_hd hv nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g'))) (g_size g') (g_want g')
            inp outp (g_direct g') jk how ag start eof past (g_level g') (g_strategy g')
            rst skip (g_err g') (msg_addr addr g') (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1) ->
  rw_cells usegs m Ag (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1).
Proof.
  intros g' m Ag hv nxt inp outp start skip how eof past rst pad0 pad1 jk ag Hm L Eh Ej Ea H. subst hv jk ag.
  unfold head_cells. apply glk_hd_to; [exact Hm| exact L| exact H].
Qed.

(** The ranges the walk reads a read handle's words in. *)
Lemma pfg_rd_rng : forall g : G, er_rd g -> g_mode g = GZ_READ -> gz_ok g ->
  0 <= s_ain (g_strm g) < 2 ^ 30 /\ 0 <= g_size g < 2 ^ 30 /\ (g_eof g = 0 \/ g_eof g = 1)
  /\ 0 <= x_have (g_x g) < 2 ^ 31 /\ - 2 ^ 31 <= g_how g < 2 ^ 31 /\ 0 <= g_fd g < 2 ^ 31.
Proof.
  intros g Her Hm Hok. destruct (Her Hm) as (E1 & _ & _ & _ & E5 & _ & E7 & _ & E9 & E10 & E11 & _).
  destruct Hok as (H1 & _ & _ & _ & H5 & H6 & _ & _ & H9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H19 & _).
  unfold in_int in *.
  assert (Hs : 0 <= g_size g < 2 ^ 30) by (destruct E9 as [E|E]; lia).
  split; [|split; [exact Hs| split; [exact E5| split; [exact H1| split; lia]]]].
  destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|]. destruct (E7 Z0) as (off & _ & H0 & Hle). lia.
Qed.

(** The COPY arm's handle when gz_load returned 0: the bytes read in [out], x.have their count, x.next = 0. *)
Definition gcp (ge : G) (acc : list Z) : G :=
  set_xnext 0 (set_have (zlen acc) (set_outb (lput (b_data (g_out ge)) 0 acc) ge)).

Lemma gcp_allocs : forall (g : G) e acc, zlen acc <= zlen (b_data (g_out g)) ->
  gz_allocs dblocks iblocks (gcp (set_eof e g) acc) = gz_allocs dblocks iblocks g.
Proof.
  intros g e acc H.
  assert (HL : zlen (lput (b_data (g_out g)) 0 acc) = zlen (b_data (g_out g)))
    by (apply GzComp.lput_len; unfold zlen in *; lia).
  destruct g as [self x mode fd path size want inb [op od] direct junk how again start eof past level strategy reset skip
                 seek err msg strm].
  unfold gcp, gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [g_out b_data b_ptr set_xnext set_have set_outb set_eof set_x set_out g_size g_in g_path g_msg g_strm g_self g_x
       x_next x_pos x_have] in *.
  rewrite HL. reflexivity.
Qed.

Lemma gcp_ok : forall (g : G) e acc, gz_ok g -> in_int e -> 0 <= zlen acc <= 2 * g_size g -> 2 * g_size g < 2 ^ 31 ->
  zlen acc <= zlen (b_data (g_out g)) -> gz_ok (gcp (set_eof e g) acc).
Proof.
  intros g e acc (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                  H19 & H20 & H21 & H22 & H23 & H24 & H25) He Ha Hl Ho.
  refine (conj _ (conj _ (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj He
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 H25)))))))))))))))))))))))).
  - change (0 <= zlen acc < 2 ^ 31). lia.
  - change (0 <= 0 <= 2 * g_size g). lia.
  - intros Hol. change (zlen (lput (b_data (g_out g)) 0 acc) = (if g_mode g =? GZ_READ then 2 else 1) * g_size g).
    rewrite GzComp.lput_len by (unfold zlen in *; lia). exact (H23 Hol).
Qed.

Lemma gcp_er : forall (g : G) e acc, er_rd g -> g_mode g = GZ_READ -> g_how g = COPY -> (e = 0 \/ e = 1) ->
  0 <= zlen acc <= 2 * g_size g -> Forall (fun c => 0 <= c < 256) acc -> er_rd (gcp (set_eof e g) acc).
Proof.
  intros g e acc H Hm Hc He Ha Hr _.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                      HJA).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj He (conj H6 (conj H7 (conj _ (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj _ (conj H17 (conj _ HJA)))))))))))))))))).
  - change (zlen acc <> 0 -> 0 <= 0 /\ 0 + zlen acc <= 2 * g_size g). intros _. lia.
  - change (Forall (fun c => 0 <= c < 256) (lput (b_data (g_out g)) 0 acc)). apply pag_Forall_lput; assumption.
  - change (g_err g = Z_BUF_ERROR -> e = 1 /\ s_ain (g_strm g) = 0 /\ g_how g = GZIP). intros E.
    destruct (H18 E) as (_ & _ & Eg). rewrite Hc in Eg. unfold COPY, GZIP in Eg. lia.
Qed.

Lemma gcp_fields : forall (g : G) e acc inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (gcp (set_eof e g) acc) inp outp outp start skip ni no how e past rst ao.
Proof.
  intros g e acc inp outp nxt start skip ni no how eof past rst ao (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) Hm.
  refine (conj H1 (conj H2 (conj _ (conj _ (conj H5 (conj H6 (conj H7 H8))))))).
  - intros _ _. change (outp = outp + 0). lia.
  - intros _. destruct (H4 Hm) as (E1 & E2 & _ & E4). exact (conj E1 (conj E2 (conj eq_refl E4))).
Qed.

(** [out] misses the state block's head and z_stream head and everything [PFetchGR.kr_of] keeps. *)
Lemma pfc_out_disj : forall (g : G) pi po, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => snd iv <= addr po \/ addr po + zlen (b_data (g_out g)) <= fst iv)
    (kr_of addr dblocks iblocks g ++ [(addr (g_self g), addr (g_self g) + 136);
                                      (addr (g_self g) + 136, addr (g_self g) + 184)]).
Proof.
  intros g pi po Hs Epi Epo H. rewrite (gz_fp_rd addr dblocks iblocks g pi po Hs Epi Epo) in H.
  cbn [app ivs_disjoint] in H. destruct H as (D0 & D1 & D2 & _).
  apply Forall_cons_iff in D0. destruct D0 as [_ D0]. apply Forall_cons_iff in D0. destruct D0 as [DSO _].
  apply Forall_cons_iff in D1. destruct D1 as [DIO _].
  apply Forall_cons_iff in D2. destruct D2 as [DOP DOR].
  cbn [fst snd] in DSO, DIO, DOP.
  unfold kr_of. apply Forall_app. split.
  - constructor; [cbn [fst snd]; unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *; lia|].
    unfold fp_of. rewrite map_app. apply Forall_app. split.
    + unfold buf_allocs. rewrite Epi. cbn [map]. constructor; [cbn [fst snd]; lia| constructor].
    + cbn [map]. constructor; [cbn [fst snd]; lia|]. rewrite map_app.
      eapply Forall_impl; [|exact DOR]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. lia.
  - unfold GZ_STATE_SIZE in DSO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor].
Qed.

Lemma pfc_owned_sub : forall (O : list (ptr * Z)) a b a' b', owned_in addr O [(a, b)] -> a <= a' -> b' <= b ->
  owned_in addr O [(a', b')].
Proof.
  intros O a b a' b' H H1 H2. inversion H as [|iv l (lo' & hi' & Hin & L1 & L2) _ E]. subst.
  constructor; [| constructor]. exists lo', hi'. cbn [fst snd] in *. split; [exact Hin| lia].
Qed.

(** A buffer after a read of [bs] into its slice [a, b): the parts before and after kept, the slice written
    ([PAvailG.pag_inbuf] without that section's context). *)
Lemma pfc_inbuf : forall (inp size : Z) (m m2 : mem) K (X bs : list Z) a b,
  u8arr usegs m inp (gz_bytes X) -> zlen X = size -> 0 <= a <= b -> b <= size -> zlen bs <= b - a ->
  keeps usegs K m m2 -> In (inp, inp + a) K -> In (inp + b, inp + size) K ->
  u8arr usegs m2 (inp + a) (gz_bytes (lput (lsub X a (b - a)) 0 bs)) ->
  u8arr usegs m2 inp (gz_bytes (lput X a bs)).
Proof.
  intros inp size m m2 K X bs a b U HX Hab Hb Hbs Hk K1 K3 Um.
  pose proof U as U0. rewrite (pgl_split3 X a b) in U0 by lia.
  unfold gz_bytes in U0. rewrite !map_app in U0.
  apply GzCompU.u8arr_app in U0 as [U1 U0]. apply GzCompU.u8arr_app in U0 as [_ U3].
  assert (LA : length (map (Z_to_bv 8) (firstn (Z.to_nat a) X)) = Z.to_nat a)
    by (rewrite length_map, length_firstn; unfold zlen in HX; lia).
  assert (LB : length (map (Z_to_bv 8) (lsub X a (b - a))) = Z.to_nat (b - a))
    by (unfold lsub; rewrite length_map, length_firstn, length_skipn; unfold zlen in HX; lia).
  rewrite LA, LB in U3.
  replace (inp + Z.of_nat (Z.to_nat a) + Z.of_nat (Z.to_nat (b - a))) with (inp + b) in U3 by lia.
  replace (inp + Z.of_nat (Z.to_nat a)) with (inp + a) in * by lia.
  assert (AG1 : agree_on m m2 inp (Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat a) X))))).
  { eapply keeps_agree_iv; [exact Hk| exact K1| lia| rewrite LA; lia]. }
  pose proof (GzCall.u8arr_agree usegs m m2 inp _ U1 AG1) as U1'.
  assert (AG3 : agree_on m m2 (inp + b) (Z.of_nat (length (map (Z_to_bv 8) (skipn (Z.to_nat b) X))))).
  { eapply keeps_agree_iv; [exact Hk| exact K3| lia| rewrite length_map, length_skipn; unfold zlen in HX; lia]. }
  pose proof (GzCall.u8arr_agree usegs m m2 (inp + b) _ U3 AG3) as U3'.
  rewrite <- (pgl_join3 X bs a b) by lia. unfold gz_bytes. rewrite !map_app.
  apply GzCompU.u8arr_app. split; [exact U1'|]. rewrite LA.
  replace (inp + Z.of_nat (Z.to_nat a)) with (inp + a) by lia.
  apply GzCompU.u8arr_app. split; [exact Um|].
  assert (LM : length (map (Z_to_bv 8) (lput (lsub X a (b - a)) 0 bs)) = Z.to_nat (b - a)).
  { rewrite length_map.
    assert (Ls : zlen (lsub X a (b - a)) = b - a) by (unfold lsub, zlen in *; rewrite length_firstn, length_skipn; lia).
    pose proof (GzComp.lput_len (lsub X a (b - a)) 0 bs ltac:(lia) ltac:(lia)) as E.
    unfold zlen in E, Ls. lia. }
  rewrite LM. replace (inp + a + Z.of_nat (Z.to_nat (b - a))) with (inp + b) by lia. exact U3'.
Qed.

Lemma pfg_call_ret : forall {X} (a : X) s Q ms, implM usegs (gret gops a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

(** gz_error on [set_have h g] against gz_error on [g]: the same tree, the results [set_have h] apart, x.have the
    handle's (1.4's gz_error stores no x.have). *)
Definition gzerr_rel (g : G) (h : Z) (x y : exc (G * St)) : Prop :=
  match x, y with
  | Unr, Unr => True
  | Ok (g2, s2), Ok (g1, s1) => s2 = s1 /\ g2 = set_have h g1 /\ x_have (g_x g1) = x_have (g_x g)
  | _, _ => False
  end.

Lemma pfg_gzerr_sim : forall (g : G) h e msg (s : St),
  tsim (gzerr_rel g h) (gz_error gops (set_have h g) e msg s) (gz_error gops g e msg s).
Proof.
  intros g h e msg s. unfold gz_error.
  change (g_msg (set_have h g)) with (g_msg g). change (g_err (set_have h g)) with (g_err g).
  rewrite !gbind_mbind. unfold mbind. cbv beta. unfold ebind.
  apply (tsim_bind (gzerr_rel g h) (gzerr_rel g h)).
  - destruct (g_msg g) as [[p bs]|].
    + rewrite !gbind_mbind. unfold mbind. cbv beta. unfold ebind.
      apply (tsim_bind eq (gzerr_rel g h)); [apply tsim_refl; intros a; reflexivity|].
      intros a b Eab. subst b. destruct a as [|[u s1]]; cbn; [exact I|].
      rewrite !gret_mret. unfold mret. cbn. split; [reflexivity| split; reflexivity].
    + rewrite !gret_mret. unfold mret. cbn. split; [reflexivity| split; reflexivity].
  - intros x y Hxy. destruct x as [|[g2 s2]], y as [|[g1 s1]]; cbn in Hxy |- *; try contradiction; [exact I|].
    destruct Hxy as (Es & Eg & Hh). subst s2 g2. cbv zeta.
    destruct msg as [mt|]; [destruct (e =? Z_MEM_ERROR)|].
    + rewrite !gret_mret. unfold mret. cbn. split; [reflexivity| split; [reflexivity| exact Hh]].
    + rewrite !gbind_mbind. unfold mbind. cbv beta. unfold ebind.
      apply (tsim_bind eq (gzerr_rel g h)); [apply tsim_refl; intros a; reflexivity|].
      intros a b Eab. subst b. destruct a as [|[q s3]]; cbn; [exact I|].
      destruct q as [q|]; rewrite !gret_mret; unfold mret; cbn; (split; [reflexivity| split; [reflexivity| exact Hh]]).
    + rewrite !gret_mret. unfold mret. cbn. split; [reflexivity| split; [reflexivity| exact Hh]].
Qed.

(** What the machine does for gz_error on [set_have h g] it does for gz_error on [g]. *)
Lemma pfg_gzerr_have : forall (g : G) h e msg s (Q : G -> St -> machine_state -> Prop) ms,
  implM usegs (gz_error gops (set_have h g) e msg) s
    (fun g2 s' ms' => forall g1, g2 = set_have h g1 -> x_have (g_x g1) = x_have (g_x g) -> Q g1 s' ms') ms ->
  implM usegs (gz_error gops g e msg) s Q ms.
Proof.
  intros g h e msg s Q ms H. unfold implM in *.
  eapply tsim_impl; [apply (pfg_gzerr_sim g h e msg s)| exact H|].
  intros [|[g2 s2]] [|[g1 s1]] ms' HR HQ; cbn in HR, HQ |- *; try contradiction; [exact I|].
  destruct HR as (Es & Eg & Hh). subst s2 g2. exact (HQ g1 eq_refl Hh).
Qed.

Section Run.
Variables (g0 : G) (c : Cl) (s0 : St) (m0 : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis Henv0 : env c s0 m0 (own (Some g0)) sp tp lo.
Hypothesis Hlo : lo <= bv_unsigned sp - stack_of FGz_fetch.
Hypothesis Hsp16 : bv_unsigned sp mod 16 = 0.

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).

(** gz_fetch's post ([PFetchGS.gz_fetch_stmtG14]'s). *)
Definition Qf : G * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0r s1r s2r s3r s4 s5 s6 s7 s8 s9 s10 s11 c s0 m0 lo [] []
    (fun r => own (Some (fst r)))
    (fun r s' m' a0' => rresG A r s' m' a0' /\ same_posG g0 (fst r) /\ (snd r = 0 -> g_size (fst r) <> 0)).

(** At the loop head: the frame pushed below [sp], the handle [g] at [A]. *)
Definition finv (g : G) (s : St) (m : mem) (j : list byte) : Prop :=
  env c s m (own (Some g)) (wz (usp + -32)) tp lo /\ frame c s0 s m0 m sp []
  /\ rw_cells usegs m (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra] /\ stk usegs m lo (usp + -32)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_erG (Some g) /\ rd_okG rd_file (Some g) s
  /\ same_posG g0 g /\ mem_inv usegs m.

Lemma pfg_env0 : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ usp < 2 ^ 63 /\ A + GZ_STATE_SIZE <= lo.
Proof.
  destruct (law_img _ _ _ _ _ _ _ Henv0) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  pose proof (law_below _ _ _ _ _ _ _ Henv0) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  rewrite Forall_forall in Hb. exact (Hb _ (in_gzfp_self addr dblocks iblocks g0)).
Qed.

Lemma pfg_lo96 : lo <= usp - 96.
Proof. pose proof Hsf96. lia. Qed.

Lemma pfg_spi : bv_unsigned (wz (usp + -32)) = usp - 32.
Proof. pose proof pfg_env0 as (H1 & H2 & H3). pose proof pfg_lo96. rewrite unsigned_lit; lia. Qed.

(** MU: gz_load's frame under gz_fetch's (COPY). *)
Lemma pfg_spl : bv_unsigned (wz (usp + -96)) = usp - 96.
Proof. pose proof pfg_env0 as (H1 & H2 & H3). pose proof pfg_lo96. rewrite unsigned_lit; lia. Qed.

Lemma pfg_sp32_mod : (usp - 32) mod 16 = 0.
Proof. replace (usp - 32) with (usp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp16. Qed.

Lemma pfg_sp96_mod : (usp - 96) mod 16 = 0.
Proof. replace (usp - 96) with (usp + (-6) * 16) by lia. rewrite Z.mod_add by lia. exact Hsp16. Qed.

(** MU: the state block is owned, so 16-aligned ([LALIGN]); the segments take it 8-aligned. *)
Lemma pfg_A8 : A mod 8 = 0.
Proof.
  pose proof (LALIGN _ _ _ _ _ _ _ Henv0) as HL16. pose proof (Forall_inv HL16) as H16. cbn [fst] in H16.
  rewrite (Z.div_mod A 16) by lia. rewrite H16, Z.add_0_r.
  replace (16 * (A / 16)) with ((2 * (A / 16)) * 8) by lia. apply Z.mod_mul. lia.
Qed.

(** A segment lemma with its section's [A] and [lo] (those its proof used); MU's segments take [A mod 8 = 0]. *)
Local Ltac seg L :=
  first [eapply L with (A := A) (lo := lo) | eapply L with (A := A) | eapply L with (lo := lo) | eapply L];
  try (match goal with |- _ mod 8 = 0 => exact pfg_A8 end).

(** MU: gz_fetch's post at its returned state, the frame(s) popped back to [sp] from the pushed [sp'] ([usp - 32]
    after a return of gz_fetch's own; [usp - 96] when gz_load's frame went with it), the handle [g]. *)
Lemma pfg_fin : forall (g : G) v s m (sp' : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (own (Some g)) sp' tp lo -> lo <= bv_unsigned sp' <= usp -> stk usegs m (bv_unsigned sp') usp ->
  frame c s0 s m0 m sp [] -> gzh s m A (Some g) -> g_mode g = GZ_READ -> gz_erG (Some g) ->
  rd_okG rd_file (Some g) s -> same_posG g0 g -> (v = 0 \/ v = -1) -> (v = 0 -> g_size g <> 0) -> frm0 fc ->
  Qf (g, v) s
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz v) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m (seg_rom usegs)).
Proof.
  laws. intros g v s m sp' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Henv Hsp' STKt Hfr Hgz Hm Her Hrok Hpos Hv Hlr
    Hfc.
  unfold Qf, gz_post. exists t0, t1, t2, (wz v), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m.
  split; [reflexivity|]. split; [exact Hfc|].
  split; [cbv beta; cbn [fst]; exact (Lpop c s m _ sp sp' tp lo s0 m0 _ Henv Henv0 ltac:(lia) STKt)|].
  split; [exact Hfr|]. split; [apply keeps_nil|].
  unfold rd_resG, rd_afterG. cbn [fst snd].
  split; [split; [rewrite pa_gzw_wz; reflexivity| split; [exact Hv| split; [exact Hm| split; [exact Hgz| split; [exact Her|
          exact Hrok]]]]]|].
  split; [exact Hpos| exact Hlr].
Qed.

(** A callee returned: the frame cells and the loop's frame carry over. *)
Lemma finv_call : forall (g g' : G) s m j s' m',
  finv g s m j -> env c s' m' (own (Some g')) (wz (usp + -32)) tp lo -> frame c s s' m m' (wz (usp + -32)) [] ->
  gzh s' m' A (Some g') -> g_mode g' = GZ_READ -> gz_erG (Some g') -> rd_okG rd_file (Some g') s' -> same_posG g g' ->
  finv g' s' m' j.
Proof.
  laws. intros g g' s m j s' m' (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI) Henv' Hfr' Hgz' Hm' Her' Hrok'
    Hpos'.
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi.
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr'| rewrite Hspi; lia| intros x H; exact H]]|].
  split.
  { apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx. eapply Labove; [exact Hfr'| rewrite Hspi; lia| exact I]. }
  split; [pose proof (Lstk _ _ _ _ _ _ _ Henv') as S'; rewrite Hspi in S'; replace (usp + -32) with (usp - 32) by lia;
          exact S'|].
  split; [exact Hgz'|]. split; [exact Hm'|]. split; [exact Her'|]. split; [exact Hrok'|].
  split; [exact (same_posG_trans _ _ _ Hpos Hpos')| exact (Lmi _ _ _ _ _ _ _ Henv')].
Qed.

(** MU: a return from gz_fetch at [PC_GFT_RET] with a1 = [v] and the handle [g]. *)
Lemma pfg_ret : forall (g : G) v s m j
    (ra' t0 t1 t2 s0' s1' a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  finv g s m j -> (v = 0 \/ v = -1) -> (v = 0 -> g_size g <> 0) -> frm0 fc ->
  evt usegs (Qf (g, v) s)
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 s0' s1' a0 (wz v) a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz PC_GFT_RET) fc None m (seg_rom usegs)).
Proof.
  intros g v s m j ra' t0 t1 t2 s0' s1' a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI) Hv Hlr Hfc.
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi. pose proof pfg_lo96 as Hlo96.
  eapply evt_mono.
  { eapply pfg_m_ret with (lo := lo) (j := j); first [exact FR | exact STK | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & -> & STK').
  apply (pfg_fin g v s m (wz (usp + -32)));
    first [exact Henv | exact Hfr | exact Hgz | exact Hm | exact Her | exact Hrok | exact Hpos | exact Hv | exact Hlr
           | exact Hfc | idtac].
  - rewrite Hspi. lia.
  - rewrite Hspi. eapply pa_stk_sub; [exact STK'| lia].
Qed.

(** MU: a return of 0 from gz_fetch at [PC_GFT_RET0] with the handle [g]. *)
Lemma pfg_ret0 : forall (g : G) s m j
    (ra' t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  finv g s m j -> g_size g <> 0 -> frm0 fc ->
  evt usegs (Qf (g, 0) s)
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz PC_GFT_RET0) fc None m (seg_rom usegs)).
Proof.
  intros g s m j ra' t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI) Hsz Hfc.
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi. pose proof pfg_lo96 as Hlo96.
  eapply evt_mono.
  { eapply pfg_m_ret0 with (lo := lo) (j := j); first [exact FR | exact STK | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & -> & STK').
  apply (pfg_fin g 0 s m (wz (usp + -32)));
    first [exact Henv | exact Hfr | exact Hgz | exact Hm | exact Her | exact Hrok | exact Hpos | exact Hfc | idtac].
  - rewrite Hspi. lia.
  - rewrite Hspi. eapply pa_stk_sub; [exact STK'| lia].
  - left. reflexivity.
  - intros _. exact Hsz.
Qed.

(** The loop from its head with [n] rounds of fuel. *)
Definition loop_ok (n : nat) : Prop :=
  forall (g : G) s m j (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  finv g s m j -> x_have (g_x g) = 0 -> frm0 fc ->
  implM usegs (gz_fetch_loop gops gfuel n g) s Qf
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom usegs)).

(** The loop test after gz_look or gz_decomp returned 0. *)
Lemma pfg_test : forall n (g : G) s m j (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  loop_ok n -> finv g s m j -> g_size g <> 0 -> frm0 fc ->
  implM usegs (gft_cont gops gfuel n g) s Qf
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz PC_GFT_TEST) fc None m (seg_rom usegs)).
Proof.
  intros n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc LP INV Hsz Hfc. unfold loop_ok in LP.
  pose proof INV as (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  destruct (pfg_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & Hzs & _ & _ & _ & _ & _ & _ & Hgok & HA0 & HA63 & L16).
  destruct (pfg_rd_rng g (Her g eq_refl) Hm Hgok) as (Hain & _ & Heof & Hhv & _ & _).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo).
  change (A + GZ_OFF_STRM) with (A + 136) in Hzs.
  apply (pfm_cont gops gret_mret gfuel).
  - intros Eh Hc. rewrite Eh in GH.
    eapply implM_evt.
    { seg gft_test_loop; first [exact GH | exact Hzs | exact MI | exact Hc | lia]. }
    intros ms1 (a0' & ->).
    apply (LP g s m j); [exact INV| exact Eh| exact Hfc].
  - intros Hc.
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0 | Nh0].
    + (* MU: x.have = 0, so eof with no input left: to the return, a1 = 0 *)
      assert (Hc2 : g_eof g <> 0 /\ s_ain (g_strm g) = 0) by (destruct Hc as [Hc|Hc]; [contradiction| exact Hc]).
      rewrite Eh0 in GH.
      eapply evt_cut.
      { seg gft_test_ret_eof; first [exact GH | exact Hzs | exact MI | exact (proj1 Hc2) | exact (proj2 Hc2) | lia]. }
      intros ms1 (a0' & ->).
      apply (pfg_ret g 0 s m j); [exact INV| left; reflexivity| intros _; exact Hsz| exact Hfc].
    + (* MU: x.have <> 0: to the return of 0 *)
      eapply evt_cut.
      { seg gft_test_ret_have; first [exact GH | exact MI | exact Nh0 | lia]. }
      intros ms1 (a0' & ->).
      apply (pfg_ret0 g s m j); [exact INV| exact Hsz| exact Hfc].
Qed.

(** A round at how = LOOK. *)
Lemma pfg_arm_look : forall n (g : G) s m j (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  loop_ok n -> finv g s m j -> x_have (g_x g) = 0 -> g_how g = LOOK -> frm0 fc ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Qf
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom usegs)).
Proof.
  intros n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc LP INV Hhave Ehow Hfc.
  pose proof INV as (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  destruct (pfg_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & _ & _ & _ & _ & _ & _ & _ & Hgok & HA0 & HA63 & L16).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi.
  apply (pfm_look gops gret_mret gbind_mbind gfuel); [exact Ehow|].
  rewrite Ehow in GH.
  eapply implM_evt.
  { seg gft_head_look; first [exact GH | exact MI | lia]. }
  intros ms1 ->.
  pose proof (LOOKC g A Ehow Hhave) as LK. unfold gz_contract, call_contract in LK.
  eapply implM_mono.
  { change (wz GZ_LOOK) with (wz (gzio_pc_u FGz_look)).
    eapply LK; [exact Henv| | rewrite Hspi; lia| rewrite Hspi; exact pfg_sp32_mod| exact Hfc].
    cbv beta. unfold rd_liveG. exact (conj (conj Hgz eq_refl) (conj Hm (conj Her Hrok))). }
  intros [ga ra0] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & _ & Hres).
  destruct Hres as [(Ec0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa Hlra]].
  cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa. cbn [fst snd].
  rewrite ret_pc_even by (unfold PC_GFT_LOOK; lia). subst c0. rewrite pa_gzw_wz.
  pose proof (finv_call g ga s m j s' m2 INV Henv2 Hfr2 Hgfa Hmga Hera Hroka Hposa) as INV2.
  pose proof INV2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MI2).
  destruct (pfg_rel_rd s' m2 A ga Hgfa Hmga) as (nx & ip & op & st & sk & ni' & no' & ti' & to' & pa & rs & ao' & q0 &
    q1 & r1 & r2 & GH2 & _ & _ & _ & _ & _ & _ & _ & Hgoka & _ & _ & _).
  destruct (pfg_rd_rng ga (Hera ga eq_refl) Hmga Hgoka) as (_ & _ & _ & _ & Hhw & _).
  split; [|split].
  - intros Er. rewrite Er.
    eapply evt_cut; [seg gft_look_m1; first [exact MI2 | lia]|]. intros ms3 ->.
    apply (pfg_ret ga (-1) s' m2 j); [exact INV2| right; reflexivity| intros C; discriminate C| exact Hfc2].
  - intros Er El. assert (Er0 : ra0 = 0) by lia. subst ra0. rewrite El in GH2.
    eapply evt_cut; [seg gft_look_look; first [exact GH2 | exact MI2 | lia]|]. intros ms3 (a0' & a1' & ->).
    apply (pfg_ret0 ga s' m2 j); [exact INV2| exact (proj1 Hlra eq_refl)| exact Hfc2].
  - intros Er El. assert (Er0 : ra0 = 0) by lia. subst ra0.
    eapply implM_evt; [seg gft_look_go; first [exact GH2 | exact El | exact MI2 | lia]|].
    intros ms3 (a0' & a1' & ->).
    apply (pfg_test n ga s' m2 j); [exact LP| exact INV2| exact (proj1 Hlra eq_refl)| exact Hfc2].
Qed.

(** Writes inside the state block's head and z_stream head leave what [kr_of] keeps, and anything else the handle owns. *)
Lemma pfg_hz : forall (g : G) m m', addr (g_self g) = A -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 184)] m m' -> munch (hz_iv addr g) m m'.
Proof.
  intros g m m' EA Hd MU. eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx.
  cbn [outside] in Hx |- *. rewrite EA in Hx. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. destruct Hx as [Hx _]. split; [lia| exact I].
Qed.

Lemma pfg_kr_keep : forall (g : G) m m', addr (g_self g) = A -> g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 184)] m m' -> wmono usegs m m' -> keeps usegs (kr_of addr dblocks iblocks g) m m'.
Proof.
  intros g m m' EA Hsz Hd MU WM. eapply munch_keeps; [exact MU| exact WM|].
  intros x Hx. destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
  cbn [outside]. split; [|exact I].
  destruct Hab as [E|Hab].
  - injection E as <- <-. rewrite EA in Hx'. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in Hx'. lia.
  - pose proof (kr_of_owned addr dblocks iblocks g (a, b) Hsz Hab) as Ho.
    pose proof (owned_sep_hz addr dblocks iblocks g _ Hd Ho) as Hs. unfold hz_iv in Hs.
    rewrite EA in Hs. cbn [disjoint_from fst snd] in Hs. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hs. lia.
Qed.

Lemma pfg_mu136 : forall (m m' : mem), munch [(A, A + 136)] m m' -> munch [(A, A + 184)] m m'.
Proof.
  intros m m' MU. eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [lia| exact I].
Qed.

(** After the machine's own head stores (inside the state block): the loop-head invariant for the new handle. *)
Lemma finv_own : forall (g g' : G) s m j m',
  finv g s m j -> munch [(A, A + 184)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  own (Some g') = own (Some g) -> gzh s m' A (Some g') -> g_mode g' = GZ_READ -> gz_erG (Some g') ->
  rd_okG rd_file (Some g') s -> same_posG g g' ->
  finv g' s m' j.
Proof.
  laws. intros g g' s m j m' (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI) MU WM MI' Eown Hgz' Hm' Her'
    Hrok' Hpos'.
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi. unfold GZ_STATE_SIZE in HAlo.
  assert (MU' : munch ((lo, bv_unsigned (wz (usp + -32))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    destruct (pfg_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao &
      pad0 & pad1 & p1 & p2 & _ & _ & _ & _ & _ & _ & _ & EA & _).
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- EA in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MU' WM MI') as [Henv' Hfr'].
  split; [rewrite Eown; exact Henv'|].
  split; [eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr'| rewrite Hspi; lia| intros x H; exact H]]|].
  split; [apply (pa_rw_cells_eq usegs m m' _ _ FR); intros x Hx; apply MU; cbn [outside];
          cbn [cells_size csize Nat.add] in Hx; split; [lia| exact I]|].
  split; [eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]; cbn; split; [lia| exact I]|].
  split; [exact Hgz'|]. split; [exact Hm'|]. split; [exact Her'|]. split; [exact Hrok'|].
  split; [exact (same_posG_trans _ _ _ Hpos Hpos')| exact MI'].
Qed.

(** A round at how = GZIP. *)
Lemma pfg_arm_gzip : forall n (g : G) s m j (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  loop_ok n -> finv g s m j -> x_have (g_x g) = 0 -> g_how g = GZIP -> frm0 fc ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Qf
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom usegs)).
Proof.
  intros n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc LP INV Hhave Ehow Hfc.
  pose proof INV as (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  destruct (pfg_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63 & L16).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi.
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & E6 & E7 & _ & E9 & E10 & _).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (E6 E) as [_ EL]. rewrite Ehow in EL. unfold GZIP, LOOK in EL. lia. }
  assert (Hsz30 : 0 < g_size g < 2 ^ 30) by (destruct E9 as [E|E]; [contradiction| lia]).
  pose proof Hfields as (Hfi & Hfo & _).
  destruct (Hfo (conj Hsz (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hsz| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng. unfold zlen in Horng.
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { intros N. destruct (E7 N) as (off & E & _). exists off. exact E. }
  apply (pfm_gzip gops gret_mret gbind_mbind gfuel); [exact Ehow|].
  rewrite Ehow in GH, Hfields. change (A + GZ_OFF_STRM) with (A + 136) in Hzs.
  eapply implM_evt.
  { seg gft_head_gzip; first [exact GH | exact Hzs | exact MI | lia]. }
  intros ms1 (a1' & m1 & -> & GH1 & ZP1 & MU1 & WM1 & MI1).
  set (ga := set_nout 0 (set_aout (g_size g * 2) g)).
  assert (MUa : munch [(A, A + 184)] m m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  (* the handle [ga] at [m1] *)
  assert (Hgz1 : gzh s m1 A (Some ga)).
  { split.
    - split; [exact EA|]. rewrite EA in Hz |- *.
      assert (KP : keeps usegs (kr_of addr dblocks iblocks g) m m1)
        by (apply pfg_kr_keep; [exact (eq_sym EA)| exact Hsz| exact Hdisj| exact MUa| exact WM1]).
      rewrite EA in GH1, ZP1.
      eapply pfr_rel with (g := g) (m := m);
        [exact zrd_keeps| exact zri_keeps| exact Hfields| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hsrc
        | exact KP| idtac| idtac| idtac| eapply pf_fields_gz; [exact Hfields| exact Hm]| reflexivity| reflexivity
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity].
      + intros Hol. pose proof Hmem as (_ & Hou & _). rewrite Eoutp in Hou |- *.
        eapply u8arr_owned_hz;
          [exact Hdisj| apply (in_fp addr _ (po, zlen (b_data (g_out g)))); apply in_owned_out; [exact Hsz| exact Epo]
          | unfold zlen; reflexivity| apply (pfg_hz g); [exact (eq_sym EA)| exact Hdisj| exact MUa]| exact WM1
          | exact (Hou Hol)].
      + eapply pfg_head_to; [exact Hm| exact L16| reflexivity| reflexivity| reflexivity| exact GH1].
      + exact ZP1.
    - intros g1 E. injection E as <-. split; [exact (pf_ok_gz g Hgok ltac:(lia))| split; assumption]. }
  assert (INV1 : finv ga s m1 j).
  { apply (finv_own g ga s m j m1); first [exact INV | exact MUa | exact WM1 | exact MI1 | reflexivity | exact Hgz1
                                         | exact Hm | idtac].
    - intros g1 E. injection E as <-. exact (Her g eq_refl).
    - intros g1 E Hm1. injection E as <-. exact (Hrok g eq_refl Hm).
    - split; [reflexivity| split; [reflexivity| split; reflexivity]]. }
  pose proof INV1 as (Henv1 & _ & _ & _ & _ & _ & Her1 & Hrok1 & _ & _).
  (* gz_decomp(state), destination [out] *)
  assert (Haout : 0 < s_aout (g_strm ga) < 2 ^ 31) by (change (0 < g_size g * 2 < 2 ^ 31); lia).
  pose proof (DECOMPC ga A outp Ehow Haout ltac:(intros C; discriminate C)) as DC.
  unfold gz_contract, call_contract in DC.
  eapply implM_mono.
  { change (wz GFT_DECOMP) with (wz (gzio_pc_u FGz_decomp)).
    eapply DC; [exact Henv1| | rewrite Hspi; lia| rewrite Hspi; exact pfg_sp32_mod| exact Hfc].
    cbv beta. split; [unfold rd_liveG; exact (conj (conj Hgz1 eq_refl) (conj Hm (conj Her1 Hrok1)))|].
    split; [exact (PDecompGS.pfd_zs_out m1 _ _ _ _ _ _ _ _ _ ZP1)|].
    split; [| intros C; discriminate C].
    intros _. exists po. split; [exact Epo|].
    change (outp = addr po + 0 /\ 0 <= 0 /\ 0 + g_size g * 2 <= 2 * g_size g). lia. }
  intros [[gb accb] rb] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & _ & Hres).
  cbn [fst snd] in Hres.
  destruct Hres as (Ec0 & Hr & Hmgb & Haftb & _ & Hposb & _ & Hszb & _).
  destruct (Haftb eq_refl) as (Hgfb & Herb & Hrokb).
  cbn [fst snd].
  rewrite ret_pc_even by (unfold PC_GFT_DECOMP; lia). subst c0. rewrite pa_gzw_wz.
  pose proof (finv_call ga gb s m1 j s' m2 INV1 Henv2 Hfr2 Hgfb Hmgb Herb Hrokb Hposb) as INV2.
  pose proof INV2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MI2).
  split.
  - intros Er. rewrite Er.
    eapply evt_cut; [seg gft_dc_m1; first [exact MI2 | lia]|]. intros ms3 ->.
    apply (pfg_ret gb (-1) s' m2 j); [exact INV2| right; reflexivity| intros C; discriminate C| exact Hfc2].
  - intros Er. assert (Er0 : rb = 0) by lia. subst rb.
    eapply implM_evt; [seg gft_dc_go; first [exact MI2 | lia]|]. intros ms3 ->.
    apply (pfg_test n gb s' m2 j); [exact LP| exact INV2| exact (Hszb eq_refl)| exact Hfc2].
Qed.

(* ------------------------------------------------------------------------- *)
(* COPY: gz_load(state, state->out, state->size << 1, &(state->x.have))      *)
(* ------------------------------------------------------------------------- *)

Section Copy.
Variables (g : G) (sh : St) (mh : mem) (j jl : list byte).
Variables (nxt inp outp start skip ni no ti to past rst ao : Z) (pad0 pad1 p1 p2 : list byte).
Hypothesis INVh : finv g sh mh j.
Hypothesis Ehow : g_how g = COPY.
Hypothesis Hhave : x_have (g_x g) = 0.
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no COPY (g_eof g) past rst ao.
Hypothesis Hmem : gz_mem usegs addr dblocks iblocks mh g inp outp ni.
Hypothesis Hz : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout mh (addr (g_self g) + GZ_OFF_STRM) g ti to.
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis EA : A = addr (g_self g).
Hypothesis Hgok : gz_ok g.
Hypothesis HA0 : 0 < A.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis L16 : (16 <= length pad0)%nat.

Local Notation len := (2 * g_size g).
Local Notation dout := (b_data (g_out g)).
Local Notation P := (bv_unsigned tp + -164).
(** The head in gz_load's loop: how = COPY (1), again = 0. *)
Local Notation hd have nx eo :=
  (glk_hd have nx (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
          (g_direct g) (g_junk g) 1 0 start eo past (g_level g) (g_strategy g) rst skip (g_err g) (msg_addr addr g)
          (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1).
Local Notation zp := (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2).
(** MU: gz_load's 64-byte frame under gz_fetch's (RFetchG's [frl]): the caller's s5 .. s2, then s1 = 2, s0 = the
    state and the return into gz_fetch. *)
Local Notation frl := [CB 8 jl; C8 s5; C8 s4; C8 s3r; C8 s2r; C8 (wz 2); C8 (wz A); C8 (wz PC_GFG_LOAD_RET)].

(** gz_load's loop: [acc] read so far, x.have counting it; the head's next / eof words [nx] / [eo].  MU: gz_load's
    frame is pushed under gz_fetch's, so [env] and the free stack are at [usp - 96] and both frames are held. *)
Definition cinv (acc : list Z) (nx eo : Z) (s : St) (m : mem) : Prop :=
  env c s m (own (Some g)) (wz (usp + -96)) tp lo /\ frame c s0 s m0 m sp [] /\ rd_file s (g_fd g)
  /\ (rw_cells usegs m (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra] /\ rw_cells usegs m (usp + -96) frl)
  /\ stk usegs m lo (usp + -96)
  /\ rw_cells usegs m A (hd (zlen acc) nx eo) /\ rw_cells usegs m (A + 136) zp
  /\ u8arr usegs m outp (gz_bytes (lput dout 0 acc)) /\ keeps usegs (kr_of addr dblocks iblocks g) mh m
  /\ mem_inv usegs m.

(** gz_fetch's result after gz_load ([PFetchGM.pfm_copy]'s premise; the -1 half with nothing read: ASK F1 (c)). *)
Definition Pcopy (res : G * list Z * Z) (s' : St) (ms' : machine_state) : Prop :=
  (snd res = -1 -> zlen (snd (fst res)) = 0 ->
     evt usegs (Qf (set_have (zlen (snd (fst res)))
                      (set_outb (lput (b_data (g_out (fst (fst res)))) 0 (snd (fst res))) (fst (fst res))), -1) s') ms')
  /\ (snd res <> -1 -> evt usegs (Qf (gcp (fst (fst res)) (snd (fst res)), 0) s') ms').

Lemma pfc_facts :
  0 < g_size g < 2 ^ 30 /\ zlen dout = len /\ 0 < outp /\ outp + len <= lo
  /\ owned_in addr (own (Some g)) [(outp, outp + len)]
  /\ Forall (fun iv => snd iv <= outp \/ outp + len <= fst iv)
            (kr_of addr dblocks iblocks g ++ [(A, A + 136); (A + 136, A + 184)])
  /\ Forall (fun iv => owned_in addr (own (Some g)) [iv]) (kr_of addr dblocks iblocks g ++ [(A, A + 136); (A + 136, A + 184)])
  /\ 0 <= g_fd g < 2 ^ 31 /\ rd_file sh (g_fd g) /\ (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off)
  /\ g_mode g = GZ_READ /\ er_rd g /\ outp + len < 2 ^ 63.
Proof.
  pose proof INVh as (Henv & _ & _ & _ & Hgz & Hm & Her & Hrok & _ & _).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo).
  destruct (Her g eq_refl Hm) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & _).
  destruct (pfg_rd_rng g (Her g eq_refl) Hm Hgok) as (Hain & Hsz0 & _ & _ & _ & Hfd).
  assert (Hsz : g_size g <> 0).
  { intros E. destruct (E6 E) as [_ EL]. rewrite Ehow in EL. unfold COPY, LOOK in EL. lia. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol & _).
  assert (Hol' : out_live g) by (split; [exact Hsz| left; exact Hm]).
  specialize (Hol Hol'). rewrite Hm, Z.eqb_refl in Hol. cbv iota in Hol.
  pose proof Hfields as (Hfi & Hfo & _).
  destruct (Hfi Hsz) as (pi & Epi & Einp). destruct (Hfo Hol') as (po & Epo & Eoutp).
  pose proof (pfc_out_disj g pi po Hsz Epi Epo Hdisj) as Hdo. rewrite <- Eoutp, Hol, <- EA in Hdo.
  assert (Hin_o : In (outp, outp + len) (fp_of addr (gz_owned dblocks iblocks g))).
  { rewrite Eoutp. rewrite <- Hol. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hsz| exact Epo]. }
  pose proof (in_gzfp_owned addr dblocks iblocks g _ Hin_o) as Hin_fp.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hb.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hb.
  pose proof (proj1 (Forall_forall _ _) Hb _ Hin_fp) as Holo. cbn [snd] in Holo.
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hin_fp) as Horng. cbn [fst snd] in Horng.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  { constructor; [|constructor]. exists outp, (outp + len). split; [|cbn [fst snd]; lia].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g). exact Hin_fp. }
  split; [exact Hdo|].
  split.
  { apply Forall_forall. intros iv Hiv. constructor; [|constructor].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g).
    apply in_app_or in Hiv. destruct Hiv as [Hiv|Hiv].
    - destruct Hiv as [<-|Hiv].
      + exists A, (A + GZ_STATE_SIZE). split; [rewrite EA; apply in_gzfp_self|].
        cbn [fst snd]. rewrite EA. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + exists (fst iv), (snd iv). split; [|lia]. apply in_gzfp_owned. destruct iv as [x y].
        exact (kr_of_owned addr dblocks iblocks g (x, y) Hsz Hiv).
    - exists A, (A + GZ_STATE_SIZE). split; [rewrite EA; apply in_gzfp_self|].
      destruct Hiv as [<-|[<-|[]]]; cbn [fst snd]; unfold GZ_STATE_SIZE; lia. }
  split; [exact Hfd|]. split; [exact (Hrok g eq_refl Hm)|].
  split; [intros N; destruct (E7 N) as (off & E & _); exists off; exact E|].
  split; [exact Hm|]. split; [exact (Her g eq_refl)| lia].
Qed.

(** MU: gz_load returned 0 (eof [e] = 1, or [len] bytes with eof as it was), x.next = out, and gz_fetch returned 0:
    both frames are popped ([RFetchG.gfg_copy_full] / [gfg_copy_eof] end at gz_fetch's return), so this is the post
    itself, from the state at gz_load's sp. *)
Lemma pfc_fin : forall e acc s m (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  (e = g_eof g \/ e = 1) ->
  env c s m (own (Some g)) (wz (usp + -96)) tp lo -> frame c s0 s m0 m sp [] -> rd_file s (g_fd g) ->
  stk usegs m lo usp -> rw_cells usegs m A (hd (zlen acc) outp e) -> rw_cells usegs m (A + 136) zp ->
  u8arr usegs m outp (gz_bytes (lput dout 0 acc)) -> keeps usegs (kr_of addr dblocks iblocks g) mh m ->
  mem_inv usegs m ->
  0 <= zlen acc <= len -> Forall (fun c => 0 <= c < 256) acc -> frm0 fc ->
  Qf (gcp (set_eof e g) acc, 0) s
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz 0) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m (seg_rom usegs)).
Proof.
  intros e acc s m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc He Henv Hfr Hrd STK GH ZP U KP MI Hacc Hacr Hfc.
  pose proof pfc_facts as (Hsz & Hol & Hop & Holo & _ & _ & _ & Hfd & _ & Hsrc & Hm & Her & _).
  pose proof (pfg_er_again g Her Hm) as Eag.
  pose proof INVh as (_ & _ & _ & _ & _ & _ & _ & _ & Hpos & _).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spl as Hspl. pose proof pfg_lo96 as Hlo96.
  assert (He01 : e = 0 \/ e = 1).
  { destruct He as [-> | ->]; [| right; reflexivity]. destruct (Her Hm) as (_ & _ & _ & _ & E5 & _). exact E5. }
  assert (Eown : own (Some (gcp (set_eof e g) acc)) = own (Some g)).
  { cbn [owned]. apply gcp_allocs. lia. }
  assert (HL : zlen (lput dout 0 acc) = zlen dout) by (apply GzComp.lput_len; lia).
  apply (pfg_fin (gcp (set_eof e g) acc) 0 s m (wz (usp + -96))).
  - rewrite Eown. exact Henv.
  - rewrite Hspl. lia.
  - rewrite Hspl. eapply pa_stk_sub; [exact STK| lia].
  - exact Hfr.
  - split; [split; [exact EA|]|].
    + rewrite EA in GH, ZP |- *.
      pose proof (gcp_fields g e acc inp outp nxt start skip ni no COPY (g_eof g) past rst ao Hfields Hm) as Hf'.
      eapply pfr_rel with (g := g) (m := mh);
        [exact zrd_keeps| exact zri_keeps| exact Hfields| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hsrc
        | exact KP| intros _; exact U| idtac| exact ZP| exact Hf'| reflexivity| reflexivity| reflexivity
        | exact HL| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
      eapply pfg_head_to; [exact Hm| exact L16| reflexivity| reflexivity| exact Eag| exact GH].
    + intros g1 E. injection E as <-. split; [| split; lia].
      apply gcp_ok; [exact Hgok| unfold in_int; lia| lia| lia| lia].
  - exact Hm.
  - intros g1 E Hm1; injection E as <-; apply gcp_er; first [exact Her | exact Hm | exact Ehow | exact He01
                                                               | exact Hacr | lia].
  - intros g1 E _; injection E as <-; exact Hrd.
  - exact (same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]])).
  - left. reflexivity.
  - intros _. change (g_size g <> 0). lia.
  - exact Hfc.
Qed.

(** read failed ([e] its errno, not EAGAIN): errno read back through s1, strerror(e), gz_error(state, Z_ERRNO, text)
    with gz_load's count in x.have (1.4's gz_error leaves it; the model's handle has x.have as at entry:
    [pfg_gzerr_have]), gz_fetch returns -1.  With nothing read the handle is gz_error's; with bytes read the result
    is outside [Pcopy] (ASK F1). *)
Lemma pfc_err_arm : forall (acc : list Z) (s' : St) (m2 : mem) (e : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 < e < 4096 -> e <> 11 -> 0 <= zlen acc <= len -> Forall (fun c => 0 <= c < 256) acc ->
  env c s' m2 (own (Some g)) (wz (usp + -96)) tp lo -> frame c s0 s' m0 m2 sp [] -> rd_file s' (g_fd g) ->
  errno_at s' m2 e ->
  rw_cells usegs m2 (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra] -> rw_cells usegs m2 (usp + -96) frl ->
  rw_cells usegs m2 A (hd (zlen acc) nxt (g_eof g)) -> rw_cells usegs m2 (A + 136) zp ->
  keeps usegs (kr_of addr dblocks iblocks g) mh m2 -> u8arr usegs m2 outp (gz_bytes (lput dout 0 acc)) -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_ERRNO (Some (gstrerror gops e))) (fun g' => gret gops (g', acc, -1))) s'
    Pcopy
    (MS (mkR (wz PC_GFG_READ_RET) (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz A) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
             (wz P) (wz len) (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFG_READ_RET) fc None m2
        (seg_rom usegs)).
Proof.
  laws.
  intros acc s' m2 e t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc He Hne Hacc Hacr Henv2 Fr2 Hrd2 Herrno FR2 FRL2 GH2 ZP2
         KP2 U2 Hfc.
  pose proof pfc_facts as (Hsz & Hol & Hop & Holo & _ & _ & _ & Hfd & _ & Hsrc & Hm & Her & Ho63).
  pose proof (pfg_er_again g Her Hm) as Eag.
  pose proof INVh as (HenvH & _ & _ & _ & _ & _ & _ & _ & Hpos & _).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi. pose proof pfg_spl as Hspl.
  pose proof pfg_lo96 as Hlo96.
  assert (Hsp96 : (bv_unsigned (wz (usp + -96))) mod 16 = 0) by (rewrite Hspl; exact pfg_sp96_mod).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (Hszn : g_size g <> 0) by lia.
  (* errno's cell holds [e] *)
  pose proof (law_errno_at _ _ _ _ _ _ _ _ Henv2 Herrno) as EC.
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv2) as (_ & Htp1 & Htp2 & _).
  destruct (law_errno_ptr _ _ _ _ _ _ _ Henv2) as [Htp0 _].
  set (Kall := fp_of addr (own (Some g))).
  assert (KA : In (A, A + GZ_STATE_SIZE) Kall).
  { unfold Kall. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g). rewrite EA. apply in_gzfp_self. }
  pose proof (own_err_perm dblocks iblocks g Hszn) as HOperm.
  assert (KT : forall pn, In pn (own_err dblocks iblocks g) -> In (addr (fst pn), addr (fst pn) + snd pn) Kall).
  { intros pn Hpn. unfold Kall. apply in_fp. apply (Permutation_in _ (Permutation_sym HOperm)).
    right. apply in_or_app. right. exact Hpn. }
  assert (FRk : forall c' sa sb ma mb, frame c' sa sb ma mb (wz (usp + -96)) [] ->
            rw_cells usegs ma (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra] ->
            rw_cells usegs mb (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra]).
  { intros c' sa sb ma mb Hf Hc. apply (pa_rw_cells_eq usegs ma mb _ _ Hc). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx.
    eapply Labove; [exact Hf| rewrite Hspl; lia| exact I]. }
  assert (FRLk : forall c' sa sb ma mb, frame c' sa sb ma mb (wz (usp + -96)) [] ->
            rw_cells usegs ma (usp + -96) frl -> rw_cells usegs mb (usp + -96) frl).
  { intros c' sa sb ma mb Hf Hc. apply (pa_rw_cells_eq usegs ma mb _ _ Hc). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx.
    eapply Labove; [exact Hf| rewrite Hspl; lia| exact I]. }
  assert (FRm : forall sa sb ma mb, frame c sa sb ma mb (wz (usp + -96)) [] -> frame c sa sb ma mb sp []).
  { intros sa sb ma mb Hf. eapply Lmono; [exact Hf| rewrite Hspl; lia| intros x H; exact H]. }
  (* errno read back, to strerror *)
  eapply implM_evt.
  { seg gfg_copy_err; first [exact EC | exact MI2 | lia]. }
  intros ms3 (a1' & ->).
  change (wz GFG_STRERROR) with (wz GZC_STRERROR).
  pose proof (STRERR (own (Some g)) Kall e He) as SE. unfold call_contract in SE.
  eapply implM_evt.
  { eapply pfg_call_ret. eapply SE; [exact Henv2| reflexivity| rewrite Hspl; lia| exact Hsp96| exact Hfc]. }
  intros ms6 Hp6. unfold gz_post in Hp6.
  destruct Hp6 as (q0 & q1 & q2 & c0' & c1' & c2' & c3' & c4' & c5' & c6' & c7' & q3 & q4 & q5 & q6 & F6 & fc6 & m6 & -> &
                   Hfc6 & Henv6 & Hfr6 & Hk6 & (M & -> & HMc & HMro & HMl & HMs)).
  rewrite ret_pc_even by (unfold PC_GFG_STRERR_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv6) as MI6.
  eapply implM_evt; [eapply gfg_err_strerr; first [exact MI6| lia]|].
  intros ms7 ->.
  (* the head as the model's, for the handle with gz_load's count in x.have; what strerror kept *)
  assert (GHk2 : rw_cells usegs m2 A
                   (head_cells addr (set_have (zlen acc) g) nxt inp outp start skip COPY (g_eof g) past rst pad0 pad1)).
  { eapply pfg_head_to; [exact Hm| exact L16| reflexivity| reflexivity| exact Eag| exact GH2]. }
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ GHk2 Hk6 KA) as GH6.
  unfold head_cells in GH6. rewrite gz_head_size in GH6. unfold GZ_STATE_SIZE in GH6.
  specialize (GH6 ltac:(lia) ltac:(lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ ZP2 Hk6 KA) as ZP6.
  rewrite zs_head_size in ZP6. unfold GZ_STATE_SIZE, ZSTREAM_PUB in ZP6. specialize (ZP6 ltac:(lia) ltac:(lia)).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ & Hpc
                      & Hplen & _).
  assert (KPp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (kr_of addr dblocks iblocks g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  assert (KAp : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) Kall).
  { apply (KT (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold own_err. apply in_or_app. right.
    apply in_or_app. right. left. reflexivity. }
  assert (LP : Z.of_nat (length (gz_bytes (snd (g_path g) ++ [0]))) = zlen (snd (g_path g)) + 1).
  { unfold gz_bytes. rewrite length_map, <- zlen_app1. reflexivity. }
  assert (Hpath6 : cstr usegs m6 (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [|exact Hpc].
    apply (GzCall.bytes_at_agree usegs m2 m6).
    - apply (GzCall.bytes_at_agree usegs mh m2 _ _ (proj1 Hp)).
      eapply keeps_agree_iv; [exact KP2| exact KPp| lia| rewrite LP; lia].
    - eapply keeps_agree_iv; [exact Hk6| exact KAp| lia| rewrite LP; lia]. }
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & Hout & _).
  (* gz_error(state, Z_ERRNO, text): the machine's handle has gz_load's count in x.have *)
  apply (pfm_gbind gops gbind_mbind).
  apply (pfg_gzerr_have g (zlen acc)).
  assert (Hpin : In (fst (g_path (set_have (zlen acc) g)), zlen (snd (g_path (set_have (zlen acc) g))) + 1)
                    (own_err dblocks iblocks g)).
  { unfold own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (own_err_sep addr dblocks iblocks g Hszn Hdisj) as HOdisj.
  pose proof (GZERR (set_have (zlen acc) g) Z_ERRNO (Some (gstrerror gops e)) M (own_err dblocks iblocks g) nxt inp outp
                start skip COPY (g_eof g) past rst pad0 pad1 ltac:(unfold in_int, Z_ERRNO; lia) Hinterr
                ltac:(change (0 < addr (g_self g)); lia) ltac:(change (addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63); lia)
                Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GFG_GZERROR) with (wz (gzio_pc_u FGz_error)).
  assert (Henv6' : env c s' m6 ((g_self (set_have (zlen acc) g), GZ_STATE_SIZE)
                                :: msg_allocs (set_have (zlen acc) g) ++ own_err dblocks iblocks g)
                     (wz (usp + -96)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv6]. }
  eapply implM_mono.
  { eapply GE; [exact Henv6' | | rewrite Hspl; lia | exact Hsp96 | exact Hfc6].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite self_set_have, <- EA. exact GH6.
    - exact Hpath6.
    - rewrite self_set_have, <- EA. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact HMc|]. split; [exact HMro|]. split; [exact HMl|]. split; [reflexivity|].
      intros _. exact HMs. }
  intros g2 st8 ms8 Hp8 g1 Eg2 Hh1.
  unfold gz_post in Hp8.
  destruct Hp8 as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F8 & fc8 & m8 & -> &
                   Hfc8 & Henv8 & Hfr8 & Hk8 & (Her8 & Hmok8 & Hhead8 & Hmsg8)).
  rewrite ret_pc_even by (unfold PC_GFG_GZERR_RET; lia).
  apply (pfm_gret gops gret_mret). apply evt_done. unfold Pcopy. cbn [fst snd].
  split; [| intros C; exfalso; apply C; reflexivity].
  intros _ Ez.
  (* nothing was read: the handle is gz_error's *)
  assert (Eacc : acc = []) by (destruct acc; [reflexivity| exfalso; unfold zlen in Ez; cbn [length] in Ez; lia]).
  subst acc.
  destruct Her8 as (h' & e' & mg & Eg' & He' & Hh').
  assert (Eh' : h' = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; reflexivity]).
  subst h'. subst g2.
  assert (Eg1 : g1 = set_msg mg (set_err e' (set_have 0 (set_have 0 g)))).
  { rewrite <- (set_have_same g1 0 (eq_trans Hh1 Hhave)). exact (eq_sym Eg2). }
  subst g1.
  rewrite lput_nil. change (zlen (@nil Z)) with 0. rewrite (gerro_fin0 g e' mg).
  rewrite lput_nil in U2.
  pose proof (Lmi _ _ _ _ _ _ _ Henv8) as MI8.
  pose proof (Lstk _ _ _ _ _ _ _ Henv8) as S8. rewrite Hspl in S8. replace (usp - 96) with (usp + -96) in S8 by lia.
  pose proof (FRLk _ _ _ _ _ Hfr8 (FRLk _ _ _ _ _ Hfr6 FRL2)) as FRL8.
  eapply evt_cut; [seg gfg_err_ret; first [exact FRL8 | exact S8 | exact MI8 | lia]|].
  intros ms9 (y0 & y1 & y2 & z2 & z3 & z4 & z5 & z6 & z7 & y3 & y4 & y5 & y6 & -> & STK9).
  apply (pfg_ret (gerro g 0 e' mg dout) (-1) st8 m8 j); [| right; reflexivity| intros C; discriminate C| exact Hfc8].
  (* the loop-head invariant for the handle gz_error left *)
  assert (KTail : forall pn, In pn (buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                                    :: z_allocs dblocks iblocks g) -> In pn (own_err dblocks iblocks g)).
  { intros pn Hpn. unfold own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
    apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  assert (KPe : keeps usegs (kept_erro addr dblocks iblocks g) mh m8).
  { eapply keeps_trans; [eapply keeps_trans|].
    - eapply keeps_incl; [exact KP2|]. intros iv Hiv. destruct Hiv as [<-|Hiv]; [left; reflexivity|]. right.
      unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))).
      apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. destruct Hpn as [<-|Hpn]; [left; reflexivity| right].
      apply in_or_app. right. exact Hpn.
    - eapply keeps_sub; [exact Hk6|]. apply not_outside_sub. constructor.
      + exists (A, A + GZ_STATE_SIZE). split; [exact KA|]. cbn [fst snd]. rewrite EA.
        unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply KT. apply KTail. exact Hpn.
    - eapply keeps_sub; [exact Hk8|]. apply not_outside_sub. constructor.
      + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
        apply KTail. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hszn (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Hout_e : In (po, zlen dout) (own_err dblocks iblocks g)).
  { unfold own_err, buf_allocs. rewrite Epo. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  assert (Hout_o : In (outp, outp + zlen dout) (fp_of addr (own_err dblocks iblocks g))).
  { rewrite Eoutp. exact (in_fp addr _ (po, zlen dout) Hout_e). }
  assert (Hout_k : In (outp, outp + zlen dout) Kall) by (rewrite Eoutp; exact (KT _ Hout_e)).
  assert (U8 : u8arr usegs m8 outp (gz_bytes dout)).
  { assert (LU : Z.of_nat (length (gz_bytes dout)) = zlen dout) by (unfold gz_bytes; rewrite length_map; reflexivity).
    apply (GzCall.u8arr_agree usegs m6 m8).
    - apply (GzCall.u8arr_agree usegs m2 m6 _ _ U2).
      eapply keeps_agree_iv; [exact Hk6| exact Hout_k| lia| rewrite LU; lia].
    - eapply keeps_agree_iv; [exact Hk8| right; exact Hout_o| lia| rewrite LU; lia]. }
  assert (ZP8 : rw_cells usegs m8 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite EA in ZP6.
    eapply pa_keeps_cells; [exact ZP6| exact Hk8| left; reflexivity| rewrite self_set_have; unfold GZ_OFF_STRM; lia|].
    rewrite zs_head_size, self_set_have. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. lia. }
  split.
  { (* MU: gz_load's frame is popped: back at gz_fetch's loop sp *)
    assert (Henv8p : env c st8 m8 (own (Some (gerro g 0 e' mg dout))) (wz (usp + -96)) tp lo)
      by (eapply Lperm; [exact (gerro_perm dblocks iblocks g 0 e' mg dout Hszn eq_refl)| exact Henv8]).
    assert (STKt8 : stk usegs m8 (bv_unsigned (wz (usp + -96))) (bv_unsigned (wz (usp + -32)))).
    { rewrite Hspl, Hspi. replace (usp - 32) with (usp + -32) by lia. eapply pa_stk_sub; [exact STK9| lia]. }
    exact (Lpop c st8 m8 _ (wz (usp + -32)) (wz (usp + -96)) tp lo sh mh _ Henv8p HenvH
             ltac:(rewrite Hspl, Hspi; lia) STKt8). }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr2 (FRm _ _ _ _ Hfr6)) (FRm _ _ _ _ Hfr8))|].
  split; [exact (FRk _ _ _ _ _ Hfr8 (FRk _ _ _ _ _ Hfr6 FR2))|].
  split; [exact STK9|].
  split.
  { split; [split; [exact EA|]|].
    - rewrite EA.
      eapply gerro_rel;
        first [exact zrd_keeps | exact zri_keeps | exact zrd_frame | exact zri_frame | exact Hfields | exact Hmem
               | exact Hz | exact Hdisj | exact Hrng | exact ZP8 | exact Hm | exact Hszn | exact Hsrc | exact KPe
               | exact U8 | reflexivity | idtac].
      + exact Hhead8.
      + intros p bs Em. exact (Hmsg8 p bs Em).
    - intros g1 E. injection E as <-. split; [| split; lia].
      apply gerro_ok; [exact Hgok| exact He'| reflexivity]. }
  split; [exact Hm|].
  split; [intros g1 E; injection E as <-; apply gerro_er; [exact Her| exact Hm| exact He'| exact Hmok8| exact Hout]|].
  split; [intros g1 E _; injection E as <-;
          exact (rd_frame _ _ _ _ _ _ _ _ Hfr8 (rd_frame _ _ _ _ _ _ _ _ Hfr6 Hrd2))|].
  split; [exact (same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]]))|].
  exact MI8.
Qed.

(** gz_load's loop from its head, [acc] read so far. *)
Lemma pfc_loop : forall (k : nat) (acc : list Z) (s : St) (m : mem)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  cinv acc nxt (g_eof g) s m -> 0 <= zlen acc <= len -> Forall (fun c => 0 <= c < 256) acc -> frm0 fc ->
  implM usegs (gz_load_loop gops k g len acc) s Pcopy
    (MS (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) (wz A) (wz (zlen acc)) a1 a2 a3 a4 a5 a6 a7 (wz P) (wz len)
             (wz outp) (wz 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_GFG_CLOOP) fc None m (seg_rom usegs)).
Proof.
  laws.
  pose proof pfc_facts as (Hsz & Hol & Hop & Holo & Hown_o & Hdo & Howk & Hfd & _ & Hsrc & Hm & Her & Ho63).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi. pose proof pfg_spl as Hspl.
  pose proof pfg_lo96 as Hlo96. pose proof HAlo as HAloF. unfold GZ_STATE_SIZE in HAlo.
  assert (Hsp96 : (bv_unsigned (wz (usp + -96))) mod 16 = 0) by (rewrite Hspl; exact pfg_sp96_mod).
  induction k as [|k IH]; intros acc s m ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Hacc Hacr Hfc.
  { cbn [gz_load_loop]. rewrite gunr_munr. apply implM_unr. }
  destruct INV as (Henv & Hfr & Hrd & (FR & FRL) & STK & GH & ZP & U & KP & MI).
  set (got := zlen acc) in *.
  set (get := Z.min (len - got) GZ_MAXPUT).
  assert (Hget : 0 <= get <= len - got /\ get <= 2 ^ 30) by (subst get; unfold GZ_MAXPUT; lia).
  (* the machine to read's entry *)
  eapply implM_evt.
  { seg gfg_copy_read; first [exact GH | exact MI | lia]. }
  intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
  cbn [gz_load_loop]. change (Z.min (len - zlen acc) GZ_MAXPUT) with get.
  apply (pfm_gbind gops gbind_mbind). unfold c_read. apply (pfm_gbind gops gbind_mbind).
  set (Bf := outp + got). set (w := lsub (lput dout 0 acc) got get).
  assert (LX : zlen (lput dout 0 acc) = len) by (rewrite GzComp.lput_len by lia; exact Hol).
  assert (Hwl : zlen w = get) by (unfold w, lsub, zlen in *; rewrite length_firstn, length_skipn; lia).
  set (Kx := kr_of addr dblocks iblocks g ++ [(A, A + 136); (A + 136, A + 184); (outp, Bf); (Bf + get, outp + len);
                                              (usp + -96, usp)]).
  assert (Hdst : dst_ok addr (own (Some g)) [] Bf (zlen w)).
  { left. split; [reflexivity|]. apply (pfc_owned_sub _ outp (outp + len)); [exact Hown_o| unfold Bf; lia| lia]. }
  assert (Hdisj' : disj_all [(Bf, Bf + zlen w)] Kx).
  { unfold disj_all, Kx.
    change [(A, A + 136); (A + 136, A + 184); (outp, Bf); (Bf + get, outp + len); (usp + -96, usp)]
      with ([(A, A + 136); (A + 136, A + 184)] ++ [(outp, Bf); (Bf + get, outp + len); (usp + -96, usp)]).
    rewrite app_assoc. apply Forall_app. split.
    - eapply Forall_impl; [|exact Hdo]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [unfold Bf; lia| exact I].
    - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd disjoint_from]; (split; [unfold Bf; lia | exact I]). }
  pose proof (READ (own (Some g)) [] Kx (g_fd g) Bf w Hfd ltac:(lia) Hdst Hdisj') as RD. unfold call_contract in RD.
  replace (gsys_read gops (g_fd g) get) with (gsys_read gops (g_fd g) (zlen w)) by (rewrite Hwl; reflexivity).
  assert (Usl : u8arr usegs m Bf (gz_bytes w)).
  { pose proof U as U0.
    rewrite (pgl_split3 (lput dout 0 acc) got (got + get)) in U0 by lia.
    unfold gz_bytes in U0. rewrite !map_app in U0.
    apply GzCompU.u8arr_app in U0 as [_ U0]. apply GzCompU.u8arr_app in U0 as [U0 _].
    rewrite length_map, length_firstn in U0.
    replace (outp + Z.of_nat (Nat.min (Z.to_nat got) (length (lput dout 0 acc)))) with Bf in U0
      by (unfold Bf; unfold zlen in LX; lia).
    replace (got + get - got) with get in U0 by lia. exact U0. }
  eapply implM_mono.
  { change (wz GI_READ) with (wz GZC_READ). eapply RD; [exact Henv | | | | exact Hfc].
    - cbv beta. split; [exact Hrd|]. split; [exact Usl|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite Hwl; reflexivity|]. split; [| left; reflexivity].
      unfold kx_off, Kx.
      change [(A, A + 136); (A + 136, A + 184); (outp, Bf); (Bf + get, outp + len); (usp + -96, usp)]
        with ([(A, A + 136); (A + 136, A + 184)] ++ [(outp, Bf); (Bf + get, outp + len); (usp + -96, usp)]).
      rewrite app_assoc. apply Forall_app. split; [eapply Forall_impl; [|exact Howk]; intros iv H; left; exact H|].
      apply Forall_cons; [left; apply (pfc_owned_sub _ outp (outp + len)); [exact Hown_o| cbn; lia| cbn; unfold Bf; lia]|].
      apply Forall_cons; [left; apply (pfc_owned_sub _ outp (outp + len)); [exact Hown_o| cbn; unfold Bf; lia| cbn; lia]|].
      apply Forall_cons; [right; rewrite Hspl; cbn; lia|]. apply Forall_nil.
    - rewrite Hspl. lia.
    - exact Hsp96. }
  intros [r bs] s' ms2 Hpost.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Ec0 & Hrd2 & Hrr & Hpos & Hneg).
  cbn [fst snd] in *. subst c0.
  rewrite ret_pc_even by (unfold PC_GFG_READ_RET; lia).
  (* what the read kept *)
  assert (KA : In (A, A + 136) Kx) by (unfold Kx; apply in_or_app; right; left; reflexivity).
  assert (KZ : In (A + 136, A + 184) Kx) by (unfold Kx; apply in_or_app; right; right; left; reflexivity).
  assert (KF : In (usp + -96, usp) Kx) by (unfold Kx; apply in_or_app; right; right; right; right; right; left; reflexivity).
  assert (KP1 : In (outp, Bf) Kx) by (unfold Kx; apply in_or_app; right; right; right; left; reflexivity).
  assert (KP3 : In (Bf + get, outp + len) Kx) by (unfold Kx; apply in_or_app; right; right; right; right; left; reflexivity).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ FR Hk2 KF) as FR2. specialize (FR2 ltac:(lia) ltac:(cbn; lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ FRL Hk2 KF) as FRL2. specialize (FRL2 ltac:(lia) ltac:(cbn; lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ GH Hk2 KA) as GH2.
  unfold glk_hd in GH2. cbn [cells_size csize Nat.add] in GH2. specialize (GH2 ltac:(lia) ltac:(lia)).
  pose proof (pa_keeps_cells _ _ _ _ _ _ _ _ ZP Hk2 KZ) as ZP2.
  rewrite zs_head_size in ZP2. unfold ZSTREAM_PUB in ZP2. specialize (ZP2 ltac:(lia) ltac:(lia)).
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hspl in STK2.
  replace (usp - 96) with (usp + -96) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (Fr2' : frame c s0 s' m0 m2 sp []).
  { eapply Ltrans; [exact Hfr|]. eapply Lmono; [exact Hfr2| rewrite Hspl; lia| intros x H; exact H]. }
  assert (KP2 : keeps usegs (kr_of addr dblocks iblocks g) mh m2).
  { eapply keeps_trans; [exact KP|]. eapply keeps_incl; [exact Hk2|]. intros iv H. unfold Kx. apply in_or_app. left.
    exact H. }
  destruct (Z_lt_le_dec r 0) as [Rneg | Rnn].
  { (* read failed: errno read back, strerror, gz_error, then gz_fetch returns -1 *)
    destruct (Hneg Rneg) as (Herrno & Uw & Hnag).
    assert (Ef : (r <? 0) = true) by (apply Z.ltb_lt; exact Rneg). rewrite Ef in *.
    rewrite pa_gzw_wz in *.
    replace (sys_failed r) with true
      by (unfold sys_failed; symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    apply (pfm_gret gops gret_mret). apply evt_done. cbv beta iota zeta.
    (* the out buffer is as before the read *)
    assert (U2 : u8arr usegs m2 outp (gz_bytes (lput (lput dout 0 acc) got []))).
    { eapply (pfc_inbuf outp len m m2 Kx (lput dout 0 acc) [] got (got + get));
        [exact U | exact LX | lia | lia | change (zlen (@nil Z)) with 0; lia | exact Hk2 | | |].
      - replace (outp + got) with Bf by (unfold Bf; lia). exact KP1.
      - replace (outp + (got + get)) with (Bf + get) by (unfold Bf; lia). exact KP3.
      - rewrite lput_nil. replace (got + get - got) with get by lia.
        replace (outp + got) with Bf by (unfold Bf; lia). exact Uw. }
    rewrite lput_nil in U2.
    (* no read on a handle's fd answers EAGAIN (read_spec's appended conjunct) *)
    assert (Hne11 : - r <> 11) by (clear -Hnag; unfold EAGAIN in Hnag; lia).
    unfold blocked, EAGAIN.
    replace (- r =? 11) with false by (symmetry; apply Z.eqb_neq; exact Hne11).
    cbn [andb]. cbv iota.
    apply (pfc_err_arm acc s' m2 (- r)); first [exact Henv2 | exact Fr2' | exact Hrd2 | exact Herrno | exact FR2 | exact FRL2
                                              | exact GH2 | exact ZP2 | exact KP2 | exact U2 | exact Hfc2 | exact Hacr
                                              | exact Hne11 | lia]. }
  destruct (Hpos Rnn) as (Erl & Erw & Umid & Hbr).
  assert (Ef : (r <? 0) = false) by (apply Z.ltb_ge; exact Rnn). rewrite Ef in *.
  rewrite pa_gzw_wz in *.
  replace (sys_failed r) with false by (unfold sys_failed; symmetry; apply andb_false_intro2; apply Z.ltb_ge; lia).
  apply (pfm_gret gops gret_mret). apply evt_done. cbv beta iota.
  assert (U2 : u8arr usegs m2 outp (gz_bytes (lput dout 0 (acc ++ bs)))).
  { replace (lput dout 0 (acc ++ bs)) with (lput (lput dout 0 acc) (0 + zlen acc) bs)
      by (apply lput_app; lia).
    rewrite Z.add_0_l. fold got.
    eapply (pfc_inbuf outp len m m2 Kx (lput dout 0 acc) bs got (got + get));
      [exact U | exact LX | lia | lia | lia | exact Hk2 | | |].
    - replace (outp + got) with Bf by (unfold Bf; lia). exact KP1.
    - replace (outp + (got + get)) with (Bf + get) by (unfold Bf; lia). exact KP3.
    - replace (got + get - got) with get by lia.
      replace (outp + got) with Bf by (unfold Bf; lia). exact Umid. }
  assert (Hzb : zlen bs = r) by (symmetry; exact Erl).
  (* the head stores below are the handle's own: env and frame carry over *)
  assert (HownA : forall m3, munch [(A, A + 136)] m2 m3 -> wmono usegs m2 m3 -> mem_inv usegs m3 ->
            env c s' m3 (own (Some g)) (wz (usp + -96)) tp lo /\ frame c s0 s' m0 m3 sp []).
  { intros m3 MU3 WM3 MI3.
    assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (own (Some g))) m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
      split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
      pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- EA in Hn.
      unfold GZ_STATE_SIZE in Hn. lia. }
    destruct (Lown c s' m2 m3 _ _ tp lo Henv2 MU3' WM3 MI3) as [Henv3 Hfr3].
    split; [exact Henv3|]. eapply Ltrans; [exact Fr2'|].
    eapply Lmono; [exact Hfr3| rewrite Hspl; lia| intros x H; exact H]. }
  assert (KPh : forall m3, munch [(A, A + 136)] m2 m3 -> wmono usegs m2 m3 ->
            keeps usegs (kr_of addr dblocks iblocks g) mh m3).
  { intros m3 MU3 WM3. eapply keeps_trans; [exact KP2|].
    apply pfg_kr_keep; [exact (eq_sym EA)| lia| exact Hdisj| apply pfg_mu136; exact MU3| exact WM3]. }
  (* [out], the z_stream head, the frame and the free stack miss the head stores *)
  assert (Hdo1 : snd (A, A + 136) <= outp \/ outp + len <= fst (A, A + 136))
    by exact (proj1 (Forall_forall _ _) Hdo (A, A + 136) ltac:(apply in_or_app; right; left; reflexivity)).
  cbn [fst snd] in Hdo1.
  assert (Uto : forall l m3, Z.of_nat (length (gz_bytes l)) = len -> u8arr usegs m2 outp (gz_bytes l) ->
            munch [(A, A + 136)] m2 m3 -> u8arr usegs m3 outp (gz_bytes l)).
  { intros l m3 HLl Ul MU3. apply (GzCall.u8arr_agree usegs m2 m3 _ _ Ul). intros x Hx. apply MU3.
    rewrite HLl in Hx. cbn [outside]. split; [lia| exact I]. }
  assert (FRto : forall m3, munch [(A, A + 136)] m2 m3 ->
            rw_cells usegs m3 (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra] /\ rw_cells usegs m3 (usp + -96) frl).
  { intros m3 MU3. split.
    - apply (pa_rw_cells_eq usegs m2 m3 _ _ FR2). intros x Hx. apply MU3. cbn [outside].
      cbn [cells_size csize Nat.add] in Hx. split; [lia| exact I].
    - apply (pa_rw_cells_eq usegs m2 m3 _ _ FRL2). intros x Hx. apply MU3. cbn [outside].
      cbn [cells_size csize Nat.add] in Hx. split; [lia| exact I]. }
  assert (STKto : forall m3, munch [(A, A + 136)] m2 m3 -> wmono usegs m2 m3 -> stk usegs m3 lo (usp + -96)).
  { intros m3 MU3 WM3. eapply stk_transport_disjoint; [exact STK2| exact MU3| exact WM3|]. cbn. split; [lia| exact I]. }
  assert (ZPto : forall m3, munch [(A, A + 136)] m2 m3 -> wmono usegs m2 m3 -> rw_cells usegs m3 (A + 136) zp).
  { intros m3 MU3 WM3. eapply rw_cells_transport; [exact ZP2| exact MU3| exact WM3|]. cbn. split; [lia| exact I]. }
  destruct (Z.eq_dec r 0) as [R0 | RP].
  - (* end of file *)
    rewrite R0 in *. clear R0.
    assert (Ebs : bs = []) by (destruct bs as [|b0 bs']; [reflexivity| unfold zlen in Hzb; cbn [length] in Hzb; lia]).
    subst bs.
    rewrite app_nil_r in U2. cbv iota. apply (pfm_gret gops gret_mret).
    eapply evt_cut.
    { seg gfg_copy_eof; first [exact FRL2 | exact FR2 | exact STK2 | exact GH2 | exact MI2 | exact HAloF | lia]. }
    intros ms3 (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m3 &
                -> & GH3 & STK3 & MU3 & WM3 & MI3).
    destruct (HownA m3 MU3 WM3 MI3) as (Henv3 & Hfr3).
    apply evt_done. unfold Pcopy. cbn [fst snd]. split; [intros C; discriminate C| intros _].
    (* MU: gz_load and gz_fetch have both returned *)
    apply evt_done.
    apply (pfc_fin 1 acc s' m3);
      [right; reflexivity| exact Henv3| exact Hfr3| exact Hrd2| exact STK3| exact GH3| exact (ZPto m3 MU3 WM3)
      | apply (Uto _ m3); [unfold gz_bytes; rewrite length_map; exact LX| exact U2| exact MU3]
      | exact (KPh m3 MU3 WM3)| exact MI3| exact Hacc| exact Hacr| exact Hfc2].
  - (* bytes came in *)
    assert (Rp : 0 < r) by lia.
    assert (Ezl : zlen (acc ++ bs) = got + r) by (unfold got, zlen in *; rewrite length_app; lia).
    assert (LX2 : Z.of_nat (length (gz_bytes (lput dout 0 (acc ++ bs)))) = len).
    { unfold gz_bytes. rewrite length_map.
      change (Z.of_nat (length (lput dout 0 (acc ++ bs)))) with (zlen (lput dout 0 (acc ++ bs))).
      rewrite GzComp.lput_len by lia. exact Hol. }
    destruct r as [|p|p]; [lia | | lia].
    cbv beta iota zeta.
    rewrite (firstn_all2 bs) by (unfold zlen in Hzb; lia).
    destruct (zlen (acc ++ bs) <? len) eqn:Elt.
    + (* more to read: the loop again *)
      apply Z.ltb_lt in Elt.
      eapply implM_evt.
      { seg gfg_copy_more; first [exact GH2 | exact MI2 | lia]. }
      intros ms3 (u0 & u1 & u2 & b0 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & -> & GH3 & MU3 & WM3 &
                  MI3).
      destruct (HownA m3 MU3 WM3 MI3) as (Henv3 & Hfr3).
      rewrite <- Ezl.
      apply (IH (acc ++ bs) s' m3); [| lia | apply Forall_app; split; [exact Hacr| exact Hbr] | exact Hfc2].
      split; [exact Henv3|]. split; [exact Hfr3|]. split; [exact Hrd2|].
      split; [exact (FRto m3 MU3)|]. split; [exact (STKto m3 MU3 WM3)|].
      split; [rewrite Ezl; exact GH3|]. split; [exact (ZPto m3 MU3 WM3)|].
      split; [exact (Uto _ m3 LX2 U2 MU3)|].
      split; [exact (KPh m3 MU3 WM3)| exact MI3].
    + (* the last chunk: gz_fetch returns 0 *)
      apply Z.ltb_ge in Elt. apply (pfm_gret gops gret_mret).
      eapply evt_cut.
      { seg gfg_copy_full; first [exact FRL2 | exact FR2 | exact STK2 | exact GH2 | exact MI2 | exact HAloF | lia]. }
      intros ms3 (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m3 &
                  -> & GH3 & STK3 & MU3 & WM3 & MI3).
      destruct (HownA m3 MU3 WM3 MI3) as (Henv3 & Hfr3).
      apply evt_done. unfold Pcopy. cbn [fst snd]. split; [intros C; discriminate C| intros _].
      assert (Eg : gcp g (acc ++ bs) = gcp (set_eof (g_eof g) g) (acc ++ bs)) by (rewrite set_eof_same; reflexivity).
      rewrite Eg.
      (* MU: gz_load and gz_fetch have both returned *)
      apply evt_done.
      apply (pfc_fin (g_eof g) (acc ++ bs) s' m3);
        [left; reflexivity| exact Henv3| exact Hfr3| exact Hrd2| exact STK3| rewrite Ezl; exact GH3
        | exact (ZPto m3 MU3 WM3)| exact (Uto _ m3 LX2 U2 MU3)| exact (KPh m3 MU3 WM3)| exact MI3| lia
        | apply Forall_app; split; [exact Hacr| exact Hbr]| exact Hfc2].
Qed.

End Copy.

(** A round at how = COPY. *)
Lemma pfg_arm_copy : forall n (g : G) s m j (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  finv g s m j -> x_have (g_x g) = 0 -> g_how g = COPY -> frm0 fc ->
  implM usegs (gz_fetch_loop gops gfuel (S n) g) s Qf
    (MS (mkR ra' (wz (usp + -32)) gp tp t0 t1 t2 (wz A) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6) F (wz PC_GFT_HEAD) fc None m (seg_rom usegs)).
Proof.
  laws. intros n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Hhave Ehow Hfc.
  pose proof INV as (Henv & Hfr & FR & STK & Hgz & Hm & Her & Hrok & Hpos & MI).
  destruct (pfg_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63 & L16).
  pose proof pfg_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pfg_spi as Hspi. pose proof pfg_spl as Hspl.
  pose proof pfg_lo96 as Hlo96. pose proof HAlo as HAloF. unfold GZ_STATE_SIZE in HAlo.
  rewrite EA in Hz.
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & E6 & E7 & _ & E9 & E10 & _).
  pose proof (pfg_er_again g (Her g eq_refl) Hm) as Eag.
  assert (Hszn : g_size g <> 0).
  { intros E. destruct (E6 E) as [_ EL]. rewrite Ehow in EL. unfold COPY, LOOK in EL. lia. }
  assert (Hsz : 0 < g_size g < 2 ^ 30) by (destruct E9 as [E|E]; [contradiction| lia]).
  pose proof (Hrok g eq_refl Hm) as Hrd0.
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hszn (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hszn| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng.
  assert (Ho63 : 0 < outp /\ outp < 2 ^ 63) by (unfold zlen in Horng; lia).
  apply (pfm_copy gops gret_mret gbind_mbind gunr_munr gfuel); [exact Ehow|].
  unfold gz_load. rewrite (set_again_same g Eag). rewrite (Z.mul_comm (g_size g) 2).
  rewrite Ehow, Hhave, Eag in GH. rewrite Ehow in Hfields.
  change (A + GZ_OFF_STRM) with (A + 136) in Hzs.
  (* MU: the head at COPY: gz_load called (its 64-byte frame pushed under gz_fetch's), again = 0, to gz_load's call
     of __errno_location *)
  eapply implM_evt.
  { seg gfg_copy_entry; first [exact GH | exact STK | exact MI | exact HAloF | lia]. }
  intros ms1 (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & jl & -> &
              FRL1 & STK1 & GH1 & MU1 & WM1 & MI1).
  (* errno's cell: apart from the handle, the frames and [out] *)
  destruct (law_errno_cell _ _ _ _ _ _ _ Henv) as ((ev & ER) & TP1 & TP2 & TPd).
  destruct (law_errno_ptr _ _ _ _ _ _ _ Henv) as [TP0 TPal].
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in TPd.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (TP3 : bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164).
  { pose proof (proj1 (Forall_forall _ _) TPd _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
    rewrite <- EA in D. exact D. }
  assert (HP4 : (bv_unsigned tp + -164) mod 4 = 0).
  { rewrite <- (Z.mod_add (bv_unsigned tp + -164) 41 4) by lia.
    replace (bv_unsigned tp + -164 + 41 * 4) with (bv_unsigned tp) by lia. exact TPal. }
  assert (ER1 : rw_cells usegs m1 (bv_unsigned tp + -164) [C4 ev]).
  { eapply rw_cells_transport; [exact ER| exact MU1| exact WM1|]. cbn. unfold GZ_STATE_SIZE in TP3.
    split; [lia|]. split; [lia| exact I]. }
  (* __errno_location (three instructions on MU: a0 = tp - 164); then errno = 0; x.have = 0 *)
  change (wz GFG_ERRNO) with (wz GZL_ERRNO).
  eapply implM_evt; [eapply gzl_errno_loc; exact MI1|].
  intros ms1b ->.
  rewrite ret_pc_even by (unfold PC_GFG_ERRNO_RET; lia).
  eapply implM_evt.
  { seg gfg_copy_errno0; first [exact GH1 | exact ER1 | exact MI1 | exact HP4 | exact HAloF | lia]. }
  intros ms2 (m2 & -> & GH2 & ER2 & MU2 & WM2 & MI2).
  unfold GZ_STATE_SIZE in TP3.
  assert (MUc : munch [(usp - 96, usp - 32); (A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m2).
  { eapply munch_trans.
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (Hx1 & Hx2 & _). split; [exact Hx1| split; [exact Hx2| exact I]].
    - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *.
      destruct Hx as (_ & Hx2 & Hx3 & _). split; [exact Hx2| split; [lia| exact I]]. }
  assert (WMc : wmono usegs m m2) by exact (wmono_trans _ _ _ _ WM1 WM2).
  assert (MUe : munch ((lo, bv_unsigned (wz (usp + -32))) :: (bv_unsigned tp + -164, bv_unsigned tp + -160)
                       :: fp_of addr (own (Some g))) m m2).
  { eapply munch_weaken; [|exact MUc]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx0 & Hx1 & Hx).
    rewrite Hspi in Hx0.
    split; [lia|]. split; [|split; [exact Hx1| exact I]].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- EA in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  (* errno's write law at the pushed sp: env at gz_load's frame, the client framed with nothing *)
  destruct (law_errno c s m m2 (own (Some g)) (wz (usp + -32)) (wz (usp + -96)) tp lo Henv
              ltac:(rewrite Hspl, Hspi; lia) MUe WMc MI2
              (ex_intro (fun e : word => rw_cells usegs m2 (bv_unsigned tp + -164) [C4 e]) (wz 0) ER2))
    as [Henv2 Hfr2].
  assert (Fr2 : frame c s0 s m0 m2 sp []).
  { eapply Ltrans; [exact Hfr|]. eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x H; exact H]. }
  assert (FR2 : rw_cells usegs m2 (usp + -32) [CB 8 j; C8 s1r; C8 s0r; C8 ra]).
  { eapply rw_cells_transport; [exact FR| exact MUc| exact WMc|]. cbn.
    split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (FRL2 := FRL1).
  eapply rw_cells_transport in FRL2; [| exact MU2 | exact WM2 | cbn; split; [lia| split; [lia| exact I]]].
  assert (STK2 := STK1).
  eapply stk_transport_disjoint in STK2; [| exact MU2 | exact WM2 | cbn; split; [lia| split; [lia| exact I]]].
  assert (ZP2 : rw_cells usegs m2 (A + 136) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact Hzs| exact MUc| exact WMc|]. cbn.
    split; [lia| split; [lia| split; [lia| exact I]]]. }
  pose proof (proj1 (Forall_forall _ _) Hbelow _ Hout_o) as Hout_lo. cbn [fst snd] in Hout_lo.
  pose proof (proj1 (Forall_forall _ _) TPd _ Hout_o) as Dout. cbn [fst snd] in Dout.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hol & _).
  specialize (Hol (conj Hszn (or_introl Hm))). rewrite Hm, Z.eqb_refl in Hol. cbv iota in Hol.
  pose proof Hfields as (Hfi & _). destruct (Hfi Hszn) as (pi & Epi & Einp).
  pose proof (pfc_out_disj g pi po Hszn Epi Epo Hdisj) as Hdo.
  pose proof (proj1 (Forall_forall _ _) Hdo (addr (g_self g), addr (g_self g) + 136)
                ltac:(apply in_or_app; right; left; reflexivity)) as D1.
  cbn [fst snd] in D1. rewrite <- EA, <- Eoutp in D1.
  assert (U2 : u8arr usegs m2 outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hszn (or_introl Hm))).
    assert (LU : Z.of_nat (length (gz_bytes (b_data (g_out g)))) = zlen (b_data (g_out g)))
      by (unfold gz_bytes; rewrite length_map; reflexivity).
    apply (GzCall.u8arr_agree usegs m m2 _ _ Hou). intros x Hx. apply MUc. rewrite LU in Hx.
    cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (KP2 : keeps usegs (kr_of addr dblocks iblocks g) m m2).
  { eapply munch_keeps; [exact MUc| exact WMc|].
    intros x Hx. destruct (not_outside_in _ _ Hx) as (a & b & Hab & Hx').
    cbn [outside].
    destruct Hab as [E|Hab].
    - injection E as <- <-. rewrite <- EA in Hx'. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in Hx'.
      split; [lia| split; [lia| split; [lia| exact I]]].
    - pose proof (kr_of_owned addr dblocks iblocks g (a, b) Hszn Hab) as Ho.
      pose proof (owned_sep_hz addr dblocks iblocks g _ Hdisj Ho) as Hs. unfold hz_iv in Hs.
      rewrite <- EA in Hs. cbn [disjoint_from fst snd] in Hs. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hs.
      pose proof (proj1 (Forall_forall _ _) TPd _ (in_gzfp_owned addr dblocks iblocks g _ Ho)) as Dt.
      cbn [fst snd] in Dt.
      pose proof (proj1 (Forall_forall _ _) Hbelow _ (in_gzfp_owned addr dblocks iblocks g _ Ho)) as Dl.
      cbn [fst snd] in Dl.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
  eapply implM_mono.
  { eapply pfc_loop;
      first [exact INV | exact Ehow | exact Hhave | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng
             | exact EA | exact Hgok | exact HA0 | exact HA63 | exact L16 | idtac].
    all: try apply Forall_nil. all: try exact Hfc. all: try (change (zlen (@nil Z)) with 0; lia).
    unfold cinv. split; [exact Henv2|]. split; [exact Fr2|]. split; [exact Hrd0|].
    split; [exact (conj FR2 FRL2)|]. split; [exact STK2|]. split; [exact GH2|]. split; [exact ZP2|].
    split; [rewrite lput_nil; exact U2|]. split; [exact KP2| exact MI2]. }
  (* [Pcopy] is pfm_copy's premise: the model says [unr] after a failed read with bytes (ASK F1 (c)) *)
  intros res s' ms' H. exact H.
Qed.

(** The loop. *)
Lemma pfg_loop : forall n, loop_ok n.
Proof.
  induction n as [|n IH]; unfold loop_ok;
    intros g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Hhave Hfc.
  - cbn [gz_fetch_loop]. rewrite gunr_munr. apply implM_unr.
  - pose proof INV as (_ & _ & _ & _ & _ & Hm & Her & _).
    destruct (Her g eq_refl Hm) as ([E|[E|E]] & _).
    + exact (pfg_arm_look n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc IH INV Hhave E Hfc).
    + exact (pfg_arm_copy n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Hhave E Hfc).
    + exact (pfg_arm_gzip n g s m j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc IH INV Hhave E Hfc).
Qed.

End Run.

(** gz_fetch(state), called with x.have = 0, at zlib 1.4. *)
Theorem gz_fetch_okG14 :
  gz_fetch_stmtG14 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_file.
Proof.
  unfold gz_fetch_stmtG14, gz_contract, call_contract. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] Hok]. destruct (Hok g eq_refl) as (Hgok & HA0 & HA63). subst file a0.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  destruct (pfg_rel_rd s m (addr (g_self g)) g Hf0 Hmode) as (nxt & inp & outp & start & skip & ni & no & ti & to & past &
    rst & ao & pad0 & pad1 & p1 & p2 & GH & _).
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & E7 & _).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off).
  { intros N. destruct (E7 N) as (off & E & _). exists off. exact E. }
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hie & _ & _ & _ & _ & _ & _ &
                      _ & Hag).
  unfold in_int in Hie, Hag.
  (* MU: the state block is owned, so 16-aligned; RFetch's entry segments take it 8-aligned *)
  assert (HA8 : addr (g_self g) mod 8 = 0).
  { pose proof (LALIGN _ _ _ _ _ _ _ Henv) as HL16. pose proof (Forall_inv HL16) as H16. cbn [fst] in H16.
    rewrite (Z.div_mod (addr (g_self g)) 16) by lia. rewrite H16, Z.add_0_r.
    replace (16 * (addr (g_self g) / 16)) with ((2 * (addr (g_self g) / 16)) * 8) by lia. apply Z.mod_mul. lia. }
  assert (Haway : forall m', munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' ->
            gzh s m' (addr (g_self g)) (Some g)).
  { intros m' MU WM. eapply pfr_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  change (wz (gzio_pc_u FGz_fetch)) with (wz GZ_FETCH).
  unfold gz_fetch.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) && (g_again g =? 0)) eqn:Ent.
  - (* a serious error, no stall: -1 at once *)
    apply andb_true_iff in Ent. destruct Ent as [E1 E2]. apply negb_true_iff, orb_false_iff in E1.
    destruct E1 as [Eo Eb]. apply Z.eqb_neq in Eo, Eb. apply Z.eqb_eq in E2.
    apply (pfm_gret gops gret_mret).
    eapply evt_mono.
    { eapply gft_entry_m1 with (A := addr (g_self g)) (lo := lo);
        first [exact STK | exact GH | exact MI | exact E2 | (unfold Z_BUF_ERROR in Eb; exact Eb)
               | (unfold Z_OK in Eo; exact Eo) | exact HA8 | lia]. }
    intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv5 Hfr5].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv5|]. split; [exact Hfr5|]. split; [apply keeps_nil|].
    split; [|split; [split; [reflexivity| split; [reflexivity| split; reflexivity]]| intros C; discriminate C]].
    unfold rd_resG, rd_afterG. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
    split; [right; reflexivity|]. split; [exact Hmode|]. split; [exact (Haway m' MU WM)| split; [exact Her| exact Hrok]].
  - (* the loop *)
    assert (Hgo : g_err g = -5 \/ g_err g = 0 \/ g_again g <> 0).
    { apply andb_false_iff in Ent. destruct Ent as [E|E].
      - apply negb_false_iff, orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E;
          [right; left; exact E| left; exact E].
      - right; right. apply Z.eqb_neq in E. exact E. }
    eapply implM_evt.
    { eapply gft_entry_go with (A := addr (g_self g)) (lo := lo);
        first [exact STK | exact GH | exact MI | exact Hgo | exact HA8 | lia]. }
    intros ms1 (a0' & a1' & m1 & j & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit; lia).
    assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
      as Henv1.
    assert (Fr1 : frame c s s m m1 sp []).
    { apply (Lloc c s m m1 sp [] lo MU1 WM1). exists (own (Some g)), tp, lo. split; [exact Henv| lia]. }
    pose proof (pfg_loop g c s m sp tp gp ra lo s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Henv Hlo Hsp gfuel) as LP.
    unfold loop_ok in LP.
    eapply LP; [| exact Hhave| exact Hfc].
    unfold finv.
    split; [exact Henv1|]. split; [exact Fr1|]. split; [exact FR1|]. split; [exact STK1|].
    split; [exact (Haway m1 MU1 WM1)|]. split; [exact Hmode|]. split; [exact Her|]. split; [exact Hrok|].
    split; [split; [reflexivity| split; [reflexivity| split; reflexivity]]| exact MI1].
Qed.

End FetchG.
