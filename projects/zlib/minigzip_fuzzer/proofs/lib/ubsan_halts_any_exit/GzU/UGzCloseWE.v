(** * GzU.UGzCloseWE — gzclose_w with lps's write answers on minigzip's UBSan image MU, zlib 1.4 (             S3,
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      2026-11-12): RE-MADE from the plain 1.4 GzC2W/PGzCloseWE (union u6).  MU's gzclose_w (0x179f4) is the plain
      build's instruction for instruction with ONE check more: the state's alignment after the NULL test
      (andi a1,s0,7; bne -> trap; [UTrap.handle_align], [law_owned_align]).  So the text is the plain 1.4 text over
      [usegs] / [gzio_pc_u] / [gzio_callee_pc_u], its pcs moved (s3/edits/uclose-p1/pcmap.spec), UC2WKitE's three
      frame lemmas in place of C2WKitE's, and the two entry walks stepping the check (s3/edits/uclose-p1/U.spec;
      the disassemblies:                          ,                          ).  The plain text's description:
    GzC2W.PGzCloseWE — gzclose_w with lps's write answers on gzio_fuzzer's image (HNE-3     ,         2026-11-03)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    GzC2W.PGzCloseW's walk for [GzR.GzWriteApiE.gzclose_w_stmtE]: the handle is live ([api_okG]) or a failed write's
    ([wclose_ok]: at [wfin], no caller buffer pending), err set or cleared; both give [wfin] and [cw_wk] (the internal
    calls' handle facts, no API invariant), which the walk carries. gz_zero at [GzContractsE.gz_zero_stmtE] (only on a
    live handle: a finished one has no seek); gz_comp(Z_FINISH) at [gz_comp_stmtE] on a live handle and at
    [gz_comp_stmtEf] on a finished one with nothing pending; the tail ([cw_tail_ok]) at gzf_e's stream relation
    (deflateEnd takes any flag).

    zlib 1.4 (g-residue, gzio item E's E forms, 2026-11-07; from the 1.4 plain PGzCloseW 719497f0): gzclose_w is at
    gzio 0x18868 and has no err test; its pending-seek test reads [skip] (ld 112(s0)) and calls 1.4's one-argument
    gz_zero(state) on the handle as it is (no seek field to clear; gz_zero_stmtE's 1.4 text keeps the ghost seek
    consistent with skip); the head notation [hde] carries [pad0_14].  The rest of the walk is 1.3.1's at the
    relocated addresses.

    gzclose_w (1.3.1: gzio 0x17338) pushes its 32-byte frame (ra, s0, s1) first.  NULL returns Z_STREAM_ERROR (a
    handle that is not writing too, which the statement excludes).  A pending seek runs gz_zero, whose error
    makes the result the handle's err; then gz_comp(state, Z_FINISH), whose error does the same; with buffers,
    deflateEnd and free(out) (unless direct) and free(in); then gz_error(state, Z_OK, NULL), free(path),
    close(fd) (Z_ERRNO if it failed) and free(state).  The theorem is [GzContracts.gzclose_w_stmt] itself
    ([gzclose_w_ok]).  The callees: gz_zero and gz_comp by [GzContracts.gz_zero_stmt] / [gz_comp_stmt] (what the
    instance proves: GzInst/GzOblW), [GzDeflCalls.dend_spec], [GzCallees.free_spec], [GzContracts.gz_error_stmt2]
    and [close_wr_spec] below; the write fd's [wr_ok] reaches gz_comp's state by [GzEnvLaws.law_wr_frame].  Only
    GzContracts' definitions are used, so the file does not depend on C2WStmts or PGzFlush. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage UTrap UGzPrintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WKitE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UC2WKitE.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section CloseWr.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

(** close(fd) of the write handle's fd (gzclose_w), as [GzReadCalls.close_rd_spec] without the read side's
    [rd_eof]: 0, or -1 when close failed; nothing the gz layer owns changes. *)
Definition close_wr_spec : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  in_int fd ->
  call_contract segs env frame (gzio_callee_pc_u CClose) (cstack_of CClose) O (c_close gops fd) [] (fp_of addr O)
    (fun _ => O) (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd)
    (fun r _ _ a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end).
End CloseWr.

(** gzclose_w's result from close's result: Z_ERRNO if it failed, else [rv]. *)
Definition cw_val (rv : Z) (rr : Z + Z) : Z := match rr with inr _ => Z_ERRNO | inl _ => rv end.

(** close's C result. *)
Definition cw_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

Lemma cw_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma cw_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

Lemma cw_lor_ones : forall y, 0 <= y < 2 ^ 64 -> Z.lor 18446744073709551615 y = 18446744073709551615.
Proof.
  intros y Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.lor_comm.
  destruct (Z.eq_dec y 0) as [E|E]; [subst y; reflexivity|].
  apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.

(** [((ret != -1) - 1) | s1] as the code computes it (sltiu, addiw, or): s1 if close returned 0, else -1. *)
Lemma cw_or_val : forall rv rr,
  wz (Z.lor (Z.land (bv_swrap 32 (Z.b2z (Z.land (cw_rc rr) 18446744073709551615 <? 18446744073709551615) + -1))
                    18446744073709551615)
            (bv_unsigned (gzw rv))) = gzw (cw_val rv rr).
Proof.
  intros rv [v|v]; cbn [cw_rc cw_val].
  - change (Z.land (bv_swrap 32 (Z.b2z (Z.land 0 18446744073709551615 <? 18446744073709551615) + -1))
                   18446744073709551615) with 0.
    rewrite Z.lor_0_l. apply Z_to_bv_bv_unsigned.
  - change (Z.land (bv_swrap 32 (Z.b2z (Z.land (-1) 18446744073709551615 <? 18446744073709551615) + -1))
                   18446744073709551615) with 18446744073709551615.
    pose proof (bv_unsigned_in_range 64 (gzw rv)) as R. unfold bv_modulus in R. cbn in R.
    rewrite cw_lor_ones by lia. unfold gzw, Z_ERRNO. change ((-1) mod 2 ^ 64) with 18446744073709551615. reflexivity.
Qed.

(* zlib 1.4 (g-residue): 1.3.1's [cw_seek0_ok] (gz_ok (set_seek 0 g)) is dropped: false under 1.4's seek law
   whenever skip <> 0 (TL 14:24Z s1 booking), and 1.4's gzclose_w clears no seek field. *)

(** What gzclose_w's walk keeps of the write handle (    ): writing, the entry's fd, and the internal calls' handle
    facts; no API invariant (a failed write's handle has none). *)
Definition cw_wk {ptr DS IS : Type} (g0 g' : gzst ptr DS IS) : Prop :=
  g_mode g' = GZ_WRITE /\ g_fd g' = g_fd g0 /\ fresh_ok g' /\ msg_ok g' /\ out_ok g' /\ src_ok g' /\ room_ok g'.

(** What an internal call gives back keeps [cw_wk]. *)
Lemma cw_wk_back : forall {ptr DS IS : Type} (g0 g g' : gzst ptr DS IS),
  cw_wk g0 g -> fresh_ok g' -> msg_ok g' -> out_ok g' -> w_back g g' -> cw_wk g0 g'.
Proof.
  intros ptr DS IS g0 g g' (Hmw & Efd & _ & _ & _ & Hsrc & Hroom) Hfr Hmsg Hout (Emd' & Efd' & Hsr & _).
  destruct (Hsr Hsrc Hroom) as [Hsrc' Hroom'].
  split; [rewrite Emd'; exact Hmw|]. split; [rewrite Efd'; exact Efd|].
  split; [exact Hfr|]. split; [exact Hmsg|]. split; [exact Hout|]. split; [exact Hsrc'| exact Hroom'].
Qed.

Section CW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
(**       lps refuses an n-byte write on fd ([GzCalleesE.wr_refused]). *)
Variable wr_refused : St -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hheap : law_heap_below addr env.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
(** A direct write handle has no [out] and no stream state, at any size: what gzclose_w's direct branch needs,
    since [GzRel.gz_owned] counts both once size <> 0.  It is [GzContracts.fresh_ok]'s second part (batch C's C6),
    so the callees' statements need not carry it: it follows from their [fresh_ok]. *)
Definition dir1 (g : G) : Prop := g_direct g <> 0 -> b_ptr (g_out g) = None /\ s_z (g_strm g) = ZNone.

Hypothesis Hzero : gz_zero_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok.
Hypothesis Hcomp : gz_comp_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                     iblocks env frame wr_ok wr_refused.
Hypothesis HcompF : gz_comp_stmtEf usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
(**       gz_comp(Z_FINISH) on a stale handle (its retry of the refused write fails again). *)
Hypothesis HcompS : gz_comp_stmtEs usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok wr_refused.
Hypothesis DEND : dend_spec usegs gops gzio_callee_pc_u cstack_of addr zrd dblocks env frame.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis CLOSE : close_wr_spec usegs gops cstack_of addr env frame.
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hcstk_nn : forall f, 0 <= cstack_of f.
Hypothesis Hstk_zero : 32 + stack_of FGz_zero <= stack_of FGzclose_w.
Hypothesis Hstk_comp : 32 + stack_of FGz_comp <= stack_of FGzclose_w.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stack_of FGzclose_w.
Hypothesis Hstk_free : 32 + cstack_of CFree <= stack_of FGzclose_w.
Hypothesis Hstk_dend : 32 + cstack_of CDeflateEnd <= stack_of FGzclose_w.
Hypothesis Hstk_close : 32 + cstack_of CClose <= stack_of FGzclose_w.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzfe' := (gzf_e usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation wfin' := (wfin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation zrde := (fun (_ : bool) (m0 : mem) (S : Z) (d0 : DS) => exists b, zrd b m0 S d0).
Local Notation own := (owned dblocks iblocks).

(** zlib 1.4 (g-residue): [GzWriteApiE.wfin] without its seek clause.  1.4's ghost seek follows [skip], and a gz_zero
    that fails part way leaves skip set, so the walk carries only what the tail and [gz_comp_stmtEf] read of a
    finished handle: nothing pending. *)
Definition wfin0 (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  gzf' s m file f \/ (gzfe' s m file f /\ forall g, f = Some g -> s_ain (g_strm g) = 0).

Lemma wfin0_of : forall s m file f, wfin' s m file f -> wfin0 s m file f.
Proof.
  intros s m file f [H| [He Hz]]; [left; exact H| right; split; [exact He|]].
  intros g E. exact (proj1 (Hz g E)).
Qed.

(** As [C2WKitE.wfin_rel]: the head cells (at any stream relation) and the fields' ranges. *)
Lemma wfin0_rel : forall (s : St) (m : mem) (file : Z) (g : G), wfin0 s m file (Some g) ->
  (file = addr (g_self g)
   /\ gz_rel usegs addr (fun _ _ _ _ => True) zri d_tin d_tout i_tin i_tout dblocks iblocks m file g)
  /\ (gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63).
Proof.
  intros s m file g [[[Hfile Hrel] Hok]| [[[Hfile Hrel] Hok] Hz]].
  - split; [split; [exact Hfile| eapply gz_rel_zrd_mono; [| exact Hrel]; intros; exact I]| exact (Hok g eq_refl)].
  - pose proof (Hz g eq_refl) as Ha0.
    pose proof (GzStale.gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel (GzStale.in_short_ain0 g Ha0)) as Hrel'.
    split; [split; [exact Hfile| eapply gz_rel_zrd_mono; [| exact Hrel']; intros; exact I]| exact (Hok g eq_refl)].
Qed.

(* a branch on a C int loaded by lw: the condition as zify_cond leaves it, cleaned for lia; a branch that
   contradicts the context is closed *)
Local Ltac cw_kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).
Local Ltac cbr K := brf K; cw_kclean K; try (exfalso; lia).

Ltac cw_laws :=
  let L := fresh "L" in
  pose proof Hlaws as L;
  destruct L as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma cw_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma cw_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** Back to [implM] after machine steps, when the stepper has beta-reduced the post (a lambda continuation). *)
Lemma cw_implM_into : forall {A} (c : @M St A) s (Q : A -> St -> machine_state -> Prop) ms,
  implM usegs c s Q ms -> ITree.impl usegs (Nodes.at_node usegs) (c s) (ITree.epost (fun p => Q (fst p) (snd p))) ms.
Proof. intros A c s Q ms H. exact H. Qed.

(** gzclose_w's post, for the entry's registers and world. *)
Definition cw_Q (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    : option G * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => own (fst r))
    (fun r s' m' a0' => res_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0'
                        /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).

Section Tail.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo file : Z) (sE : St) (mE : mem)
          (OE : list (ptr * Z)) (jk : list byte) (g : G) (rv : Z).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE OE sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzclose_w.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0 <= lo.
Hypothesis Hfile : file = A.
Hypothesis Hrv : in_int rv.
Hypothesis Hgok : gz_ok g.
Hypothesis HA0 : 0 < A.
Hypothesis HAhi : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis Hmsgok : msg_ok g.

Local Notation Q := (cw_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo file).

Lemma cw_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32.
Proof. pose proof (Hstk_nn FGz_zero). apply sp_minus_c3. lia. Qed.

Lemma cw_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite cw_sp'. rewrite <- (Z.mod_add (bv_unsigned sp + -32) 2 16) by lia.
  replace (bv_unsigned sp + -32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** Between gzclose_w's calls: what the gz layer owns, the client framed since the entry, the frame. *)
Definition cw_inv (st : St) (m : mem) (O : list (ptr * Z)) : Prop :=
  env c st m O (wz (bv_unsigned sp + -32)) tp lo /\ frame c sE st mE m sp []
  /\ rw_cells usegs m (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra].

Lemma cw_after_call : forall st st' m m' O O',
  cw_inv st m O -> frame c st st' m m' (wz (bv_unsigned sp + -32)) [] ->
  env c st' m' O' (wz (bv_unsigned sp + -32)) tp lo -> cw_inv st' m' O'.
Proof.
  intros st st' m m' O O' (Henv & Hfr & FR) Hfr' Henv'. cw_laws.
  split; [exact Henv'|]. split.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr'
                                          ltac:(rewrite cw_sp'; lia) (fun x H => H))).
  - apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite cw_sp'; lia | exact I].
Qed.

(** close returned: the result, free(state), the epilogue. *)
Lemma cw_s6 : forall (rr : Z + Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m [(g_self g, GZ_STATE_SIZE)] -> frm0 fc ->
  implM usegs (gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, cw_val rv rr))) st Q
    (MS (mkR (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xb0)%Z)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) (wz (cw_rc rr))
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xb0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros rr st m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hfc. cw_laws.
  pose proof Hinv as (Henv & Hfr & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof cw_sp' as Esp.
  unfold in_int in Hrv.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. zstep. zstep.
  ileave. apply cw_gbind.
  pose proof (FREE [] [] (g_self g) GZ_STATE_SIZE) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_free)) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv | cbv beta; reflexivity | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. apply cw_gret.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xc4)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xc4)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as (Henv3 & Hfr3 & FR3).
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as MI3.
  clear FR Henv Hfr Henv2 Hfr2 Hk2 MI.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. unfold cw_Q, gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  split.
  { eapply (Lpop c st2 m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE OE Henv3 HenvE).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR3) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr3|]. split; [apply keeps_nil|].
  cbn [fst snd]. split; [split; [apply cw_or_val | exact I]|].
  split; [destruct rr; cbn [cw_val]; unfold Z_ERRNO; lia | reflexivity].
Qed.

Local Notation PP := (addr (fst (g_path g))).
Local Notation PN := (zlen (snd (g_path g)) + 1).

Lemma cw_keeps_cells : forall K (m m' : mem) B cs lo' hi', rw_cells usegs m B cs -> keeps usegs K m m' ->
  In (lo', hi') K -> lo' <= B -> B + Z.of_nat (cells_size cs) <= hi' -> rw_cells usegs m' B cs.
Proof.
  intros K m m' B cs lo' hi' Hc Hk Hin H1 H2. eapply rw_cells_agree; [exact Hc|].
  eapply keeps_agree_iv; [exact Hk| exact Hin| exact H1| exact H2].
Qed.

(** The path's bytes, which gz_error reads. *)
Definition cw_pm (m : mem) : Prop := u8arr usegs m PP (gz_bytes (snd (g_path g) ++ [0])).

Lemma cw_pm_keeps : forall m m' K, cw_pm m -> keeps usegs K m m' -> In (PP, PP + PN) K -> cw_pm m'.
Proof.
  intros m m' K Hp HK Hin. unfold cw_pm in *. eapply GzCall.u8arr_agree; [exact Hp|].
  eapply keeps_agree_iv; [exact HK| exact Hin| lia|].
  unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
Qed.

Lemma cw_pm_munch : forall m m' W, cw_pm m -> munch W m m' -> wmono usegs m m' -> disjoint_from W PP PN -> cw_pm m'.
Proof.
  intros m m' W [Hb Hw] Hmu Hwm D. split.
  - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map, length_app.
    cbn [length]. replace (Z.of_nat (length (snd (g_path g)) + 1)) with PN by (unfold zlen; lia). exact D.
  - eapply wr_at_transport; [exact Hw| exact Hwm].
Qed.

(** gzclose_w after gz_error returned [g1]. *)
Definition cw_tail2 (g1 : G) : @M St (option G * Z)%type :=
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, cw_val rv rr)))).

Section Head.
Variables (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte).
(** The head as gz_error leaves it: [x.have], err, no message. *)
Local Notation hde h e :=
  (gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0
           (pad0_14 g pad0) pad1).

(** free(path) returned: close(fd), then [cw_s6]. *)
Lemma cw_s5 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m [(g_self g, GZ_STATE_SIZE)] -> rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (gbind gops (c_close gops (g_fd g)) (fun rr =>
                 gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, cw_val rv rr)))) st Q
    (MS (mkR (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa8)%Z)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros h e st m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv GH Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as Ok. gz_ok_parts Ok. unfold GZ_STATE_SIZE in HAhi.
  unfold gz_head in GH.
  unfold implM. apply impl_from_evt.
  zstep. rewrite sx32_wz by lia. zstep.
  ileave. apply cw_gbind.
  pose proof (CLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(unfold in_int; lia)) as CC. unfold call_contract in CC.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_close)) with (wz (gzio_callee_pc_u CClose)).
    eapply CC; [exact Henv | cbv beta; rewrite gzw_wz; reflexivity | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc]. }
  intros rr st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  cbv beta. replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xb0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xb0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  assert (Ec0 : c0 = wz (cw_rc rr)).
  { destruct rr as [v|v]; cbv beta iota in Hres; [destruct Hres as [_ E]; rewrite E; reflexivity|].
    rewrite Hres, gzw_wz. reflexivity. }
  subst c0.
  exact (cw_s6 rr st2 m2 F2 fc2 v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 Hfc2).
Qed.

(** gz_error returned (no message, the head as it left it): free(path), then [cw_s5]. *)
Lemma cw_s4 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m [(g_self g, GZ_STATE_SIZE); (fst (g_path g), PN)] -> rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (cw_tail2 g) st Q
    (MS (mkR (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa0)%Z)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros h e st m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv GH Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as Ok. gz_ok_parts Ok. unfold GZ_STATE_SIZE in HAhi.
  pose proof (keep_intro _ GH) as KGH. unfold gz_head in GH.
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  ileave. unfold cw_tail2. apply cw_gbind.
  pose proof (FREE [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) PN) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_free)) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv | cbv beta; reflexivity | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa8)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa8)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH.
  assert (GH2 : rw_cells usegs m2 A (hde h e)).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  exact (cw_s5 h e st2 m2 F2 fc2 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 GH2 Hfc2).
Qed.

(** The head as the handle has it. *)
Local Notation hd0 := (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1).

(** At 0x17558: gz_error(state, Z_OK, NULL), then [cw_s4]. *)
Lemma cw_s3 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rw_cells usegs m A hd0 -> cw_pm m -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x90)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros st m F fc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv GH PM Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Ok26).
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
                ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi Ok25 (or_introl eq_refl) HOr Hmsgok Hmr) as EC.
  cbv zeta in EC. unfold call_contract in EC.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. zstep.
  ileave. apply cw_gbind.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_gz_error)) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite cw_sp'; lia| exact cw_sp_mod| exact Hfc].
    cbv beta iota. split; [exact GH|]. split; [exact (conj (proj1 PM) Ok24)|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
  destruct Herr' as (have' & err' & msg' & -> & _ & _).
  pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
  cbv beta. replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa0)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xa0)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  exact (cw_s4 have' err' st2 m2 F2 fc2 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 Hinv2 GH2 Hfc2).
Qed.

(** At 0x17550 (free(out) returned, or a direct handle): free(in), then [cw_s3]. *)
Lemma cw_s1 : forall (pi : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  inp = addr pi ->
  cw_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rw_cells usegs m A hd0 -> cw_pm m -> frm0 fc ->
  implM usegs (gfree gops (Some pi)) st
    (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q ms')
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x88)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros pi st m F fc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Einp Hinv GH PM Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as Ok. gz_ok_parts Ok. unfold GZ_STATE_SIZE in HAhi.
  pose proof (keep_intro _ GH) as KGH. pose proof (keep_intro _ PM) as KPM. unfold head_cells, gz_head in GH.
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  apply evt_done.
  apply (cw_implM_into _ _ (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q ms')).
  pose proof (FREE [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), PN) :: msg_allocs g) pi (zlen (b_data (g_in g))))
    as FC.
  unfold call_contract in FC.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_free)) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv| cbv beta; rewrite Einp; reflexivity| rewrite cw_sp'; lia| exact cw_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x90)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x90)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH, KPM.
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold head_cells. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : cw_pm m2).
  { eapply cw_pm_keeps; [exact KPM| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. left. reflexivity. }
  exact (cw_s3 st2 m2 F2 fc2 (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x90)%Z)) v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 GH2 PM2 Hfc2).
Qed.

(** deflateEnd returned (0x17548): free(out), then [cw_s1]. *)
Lemma cw_s0 : forall (pi po : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  inp = addr pi -> outp = addr po ->
  cw_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), PN) :: msg_allocs g) ->
  rw_cells usegs m A hd0 -> cw_pm m -> frm0 fc ->
  implM usegs (gfree gops (Some po)) st
    (fun _ st1 ms1 => implM usegs (gfree gops (Some pi)) st1
       (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q ms') ms1)
    (MS (mkR (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x80)%Z)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x80)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros pi po st m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Einp Eoutp Hinv GH PM Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as Ok. gz_ok_parts Ok. unfold GZ_STATE_SIZE in HAhi.
  pose proof (keep_intro _ GH) as KGH. pose proof (keep_intro _ PM) as KPM. unfold head_cells, gz_head in GH.
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  apply evt_done.
  apply (cw_implM_into _ _ (fun _ st1 ms1 => implM usegs (gfree gops (Some pi)) st1
       (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q ms') ms1)).
  pose proof (FREE [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), PN) :: msg_allocs g) po (zlen (b_data (g_out g)))) as FC.
  unfold call_contract in FC.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_free)) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv| cbv beta; rewrite Eoutp; reflexivity| rewrite cw_sp'; lia| exact cw_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x88)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x88)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH, KPM.
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold head_cells. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : cw_pm m2).
  { eapply cw_pm_keeps; [exact KPM| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. right. left. reflexivity. }
  exact (cw_s1 pi st2 m2 F2 fc2 (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x88)%Z)) v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Einp Hinv2 GH2 PM2 Hfc2).
Qed.

End Head.

(** gzclose_w's model after gz_comp. *)
Definition cw_tail : @M St (option G * Z)%type :=
  gbind gops
    (if negb (g_size g =? 0) then
       gbind gops
         (if g_direct g =? 0 then
            gbind gops (match s_z (g_strm g) with
                        | ZDef d => gbind gops (gd_end gops d) (fun _ => gret gops tt)
                        | _ => gunr gops
                        end) (fun _ => gfree gops (b_ptr (g_out g)))
          else gret gops tt) (fun _ => gfree gops (b_ptr (g_in g)))
     else gret gops tt)
    (fun _ => gbind gops (gz_error gops g Z_OK None) cw_tail2).

Lemma cw_model_z : forall s Q' ms, g_size g = 0 ->
  evt usegs (fun ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) s Q' ms') ms ->
  implM usegs cw_tail s Q' ms.
Proof.
  intros s Q' ms Hsz H. unfold cw_tail. rewrite Hsz. cbv iota.
  replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
  apply cw_gbind. apply cw_gret. exact H.
Qed.

Lemma cw_model_dir : forall (pi : ptr) s Q' ms, g_size g <> 0 -> g_direct g <> 0 -> b_ptr (g_in g) = Some pi ->
  evt usegs (fun ms' => implM usegs (gfree gops (Some pi)) s
                          (fun _ st' ms'' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q' ms'')
                          ms') ms ->
  implM usegs cw_tail s Q' ms.
Proof.
  intros pi s Q' ms Hsz Hd Ein H. unfold cw_tail.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
  replace (g_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd).
  rewrite Ein. cbv iota.
  apply cw_gbind. apply cw_gbind. apply cw_gret. exact H.
Qed.

Lemma cw_model_nz : forall (pi po : ptr) (d : DS) s Q' ms, g_size g <> 0 -> g_direct g = 0 -> s_z (g_strm g) = ZDef d ->
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  implM usegs (gd_end gops d) s (fun _ st1 ms1 =>
    implM usegs (gfree gops (Some po)) st1 (fun _ st2 ms2 =>
      implM usegs (gfree gops (Some pi)) st2
        (fun _ st3 ms3 => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st3 Q' ms3) ms2) ms1) ms ->
  implM usegs cw_tail s Q' ms.
Proof.
  intros pi po d s Q' ms Hsz Hd Ez Ein Eout H. unfold cw_tail.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
  rewrite Hd, Ez, Ein, Eout. cbv iota. replace (0 =? 0) with true by reflexivity. cbv iota.
  apply cw_gbind. apply cw_gbind. apply cw_gbind. apply cw_gbind.
  eapply implM_mono; [exact H|]. intros u st1 ms1 H1. cbv beta. apply cw_gret. apply evt_done. exact H1.
Qed.

Lemma cw_model_unr : forall s Q' ms, g_size g <> 0 -> g_direct g = 0 -> (forall d, s_z (g_strm g) <> ZDef d) ->
  implM usegs cw_tail s Q' ms.
Proof.
  intros s Q' ms Hsz Hd Hz. unfold cw_tail.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
  rewrite Hd. cbv iota. replace (0 =? 0) with true by reflexivity. cbv iota.
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ez; [| exfalso; exact (Hz d eq_refl)|];
    apply cw_gbind; apply cw_gbind; apply cw_gbind; rewrite gunr_munr; apply implM_unr.
Qed.

(** At 0x17530 (gz_comp returned, gzclose_w's result in s1): deflateEnd and free(out) unless direct, free(in)
    with buffers, then [cw_s3]. *)
Lemma cw_tail_ok : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m (own (Some g)) ->
  GzStale.gz_rel_e usegs addr zrde zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  fresh_ok g ->
  (g_direct g <> 0 -> b_ptr (g_out g) = None /\ s_z (g_strm g) = ZNone) ->
  frm0 fc ->
  implM usegs cw_tail st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x68)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros st m F fc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrel Hfresh Hdir Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as Ok. gz_ok_parts Ok. unfold GZ_STATE_SIZE in HAhi.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & _ & _).
  pose proof Hmem as (_ & _ & _ & PM & _).
  pose proof (keep_intro _ Hhead) as KGH. pose proof (keep_intro _ PM) as KPM.
  pose proof (keep_intro _ Hzs) as KZS.
  pose proof Hhead as GH. unfold gz_head in GH.
  clear Hmem PM Hhead.
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  { (* no buffers: gz_error at once *)
    destruct (proj1 Hfresh Hsz0) as (_ & Ez0).
    apply (cw_model_z st Q _ Hsz0).
    zstep. rewrite sx32_wz by lia. zstep. cbr K.
    apply evt_done.
    assert (EO : own (Some g) = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g).
    { unfold owned, gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ez0.
      replace (0 =? 0) with true by reflexivity. cbn [app]. destruct (g_msg g) as [[p bs]|]; reflexivity. }
    rewrite EO in Hinv. unfold keep in KGH, KPM.
    eapply (cw_s3 nxt inp outp start skip how eof past rst pad0 pad1); [exact Hinv | exact KGH | exact KPM | exact Hfc]. }
  destruct (Z.eq_dec (g_direct g) 0) as [Hd0|Hd].
  2:{ (* direct: free(in) only *)
    destruct (Hdir Hd) as [Eout0 Ez0].
    pose proof Hfields as (Fin & _).
    destruct (Fin Hsz) as (pi & Ein & Einp).
    apply (cw_model_dir pi st Q _ Hsz Hd Ein).
    zstep. rewrite sx32_wz by lia. zstep. cbr K1. zstep. rewrite sx32_wz by lia. zstep. cbr K2.
    apply evt_done.
    assert (EO : own (Some g) = (g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (fst (g_path g), PN)
                                :: msg_allocs g).
    { unfold owned, gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez0, Ein, Eout0.
      replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz). cbn [app].
      destruct (g_msg g) as [[p bs]|]; reflexivity. }
    rewrite EO in Hinv. unfold keep in KGH, KPM.
    eapply (cw_s1 nxt inp outp start skip how eof past rst pad0 pad1 pi);
      [exact Einp | exact Hinv | exact KGH | exact KPM | exact Hfc]. }
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
  1, 3: apply cw_model_unr; [exact Hsz | exact Hd0 | intros d' E; rewrite Ez in E; discriminate E].
  (* compressing: deflateEnd, free(out), free(in) *)
  pose proof Hfields as (Fin & Fout & _).
  destruct (Fin Hsz) as (pi & Ein & Einp).
  assert (Hol : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as ((bz & ZR) & Eti & Eto).
  apply (cw_model_nz pi po d st Q _ Hsz Hd0 Ez Ein Eout).
  assert (EO : own (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                               :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g) ++ dblocks d).
  { unfold owned, gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  pose proof Hdisj as D.
  change (ivs_disjoint ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  assert (Hdb : forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (PP, PP + PN) (fp_of addr (gz_owned dblocks iblocks g)))
    by exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)).
  assert (Dpath : Forall (fun jv => PP + PN <= fst jv \/ snd jv <= PP) (fp_of addr (dblocks d))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply cw_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  assert (HKx : disj_all (dstate_fp addr dblocks (A + GZ_OFF_STRM) d) [(A, A + GZ_OFF_STRM); (PP, PP + PN)]).
  { unfold dstate_fp. pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply cw_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply cw_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  assert (HOs : owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                               :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g)
                  [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE). split; [left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKo : kx_off addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                               :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g)
                  (wz (bv_unsigned sp + -32)) [(A, A + GZ_OFF_STRM); (PP, PP + PN)]).
  { unfold kx_off. constructor; [left|constructor; [left|constructor]].
    - constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - constructor; [|constructor]. exists PP, (PP + PN). split; [|cbn [fst snd]; lia].
      right. right. right. left. reflexivity. }
  pose proof (DEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), PN) :: msg_allocs g)
                (A + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to d bz p1 p2 _ HKx HOs) as DC.
  unfold call_contract in DC.
  unfold implM. apply impl_from_evt.
  zstep. rewrite sx32_wz by lia. zstep. cbr K1.
  zstep. rewrite sx32_wz by lia. zstep. cbr K2.
  zstep. zstep.
  apply evt_done.
  apply (cw_implM_into _ _ (fun _ st1 ms1 => implM usegs (gfree gops (Some po)) st1 (fun _ st2 ms2 =>
           implM usegs (gfree gops (Some pi)) st2
             (fun _ st3 ms3 => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st3 Q ms3) ms2) ms1)).
  rewrite EO in Henv. unfold keep in KZS.
  eapply implM_mono.
  { change (wz (symaddr Symbols.Ubsan.s_deflateEnd)) with (wz (gzio_callee_pc_u CDeflateEnd)).
    eapply DC; [exact Henv | | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc].
    cbv beta. split; [exact KZS|]. split; [exact ZR|]. split; [reflexivity|]. exact HKo. }
  intros rc st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x80)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x80)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  rewrite EO in Hinv.
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH, KPM.
  assert (GH2 : rw_cells usegs m2 A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  assert (PM2 : cw_pm m2) by (eapply cw_pm_keeps; [exact KPM| exact Hk2| right; left; reflexivity]).
  eapply (cw_s0 nxt inp outp start skip how eof past rst pad0 pad1 pi po);
    [exact Einp | exact Eoutp | exact Hinv2 | exact GH2 | exact PM2 | exact Hfc2].
Qed.

End Tail.

(** Inside the 32-byte frame (ra, s0, s1 saved) at [pc]: [Rr] what the code point needs of s0, s1, a0, a1, a2;
    s2..s11 as at entry; the handle [g'] at [file] with [cw_wok] of the entry's [g0] and [dir1]; the world framed
    from the entry's. *)
Definition cw_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St) (ms' : machine_state)
    : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
         (m' : mem) (jk : list byte),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom usegs)
    /\ Rr r8 r9 a0 a1 a2 /\ frm0 fc'
    /\ env c s' m' (own (Some g')) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
    /\ wfin0 s' m' file (Some g') /\ cw_wk g0 g' /\ dir1 g'.

(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed from
    the entry, the saved registers unchanged. *)
Lemma cw_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W jk (ra s0 s1 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra].
Proof.
  intros until s1. intros Henv Hfr FR Esp MU Hsub WM MI. cw_laws.
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I].
Qed.

(** Back from a callee called at the frame's sp. *)
Lemma cw_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) jk (ra s0 s1 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -32)) [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  frame c s s'' m0 m' sp [] /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra].
Proof.
  intros until s1. intros Hfr Hfr' FR Esp. cw_laws.
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I].
Qed.

(** After the seek check (and gz_zero): at 0x17a24 after gz_zero's error, else at 0x17514; s0 the handle. *)
Definition cw_J (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then cw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (symaddr (Symbols.Ubsan.s_gzclose_w + 0xdc)%Z)
                        (fun r8 _ _ _ _ => r8 = wz file) (fst r) s' ms'
  else cw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (symaddr (Symbols.Ubsan.s_gzclose_w + 0x4c)%Z)
         (fun r8 _ _ _ _ => r8 = wz file) (fst r) s' ms'.

(** After gz_comp: at 0x17530, s0 the handle, s1 gzclose_w's result so far (the handle's err after gz_comp's
    error, else [rv1]). *)
Definition cw_K (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (rv1 : Z) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  cw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (symaddr (Symbols.Ubsan.s_gzclose_w + 0x68)%Z)
    (fun r8 r9 _ _ _ => r8 = wz file /\ r9 = gzw (if snd r =? -1 then g_err (fst r) else rv1)) (fst r) s' ms'
  /\ in_int (if snd r =? -1 then g_err (fst r) else rv1).

Local Notation wfin_rel' := (wfin_rel_u addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation wfin_frame' := (wfin_frame_u addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame).

Lemma cw_wk_src : forall (g0 g : G), cw_wk g0 g -> src_ok g.
Proof. intros g0 g (_ & _ & _ & _ & _ & H & _). exact H. Qed.

(** gz_comp(state, Z_FINISH), called with s1 = [rv1] and returning to [RET], then on to 0x17530: on a live handle by
    [gz_comp_stmtE], on a finished one (nothing pending) by [gz_comp_stmtEf]; their posts are the same. *)
Lemma cw_comp_ok : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (g0 g1 : G) (rv1 RET : Z) (st : St) (m1 : mem) (F : bvmap 5 word) (fc : bv 32) (jk : list byte)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  (RET = (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z) \/ RET = (symaddr (Symbols.Ubsan.s_gzclose_w + 0xec)%Z)) -> in_int rv1 ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> 0 <= lo ->
  wr_okf wr_ok s (Some g0) -> g_mode g0 = GZ_WRITE ->
  env c st m1 (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo -> frame c s st m m1 sp [] ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  wfin0 st m1 file (Some g1) -> cw_wk g0 g1 -> dir1 g1 -> frm0 fc ->
  implM usegs (gz_comp gops gfuel g1 Z_FINISH) st
    (cw_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 rv1)
    (MS (mkR (wz RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz file) (wz rv1) (wz file) (wz 4) a2 a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr Symbols.Ubsan.s_gz_comp)) fc None m1 (seg_rom usegs)).
Proof.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 g1 rv1 RET st m1 F fc jk
         t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HRET Hrv1 Hlo Hsp Hlo0 Hwok Hmw0 Henv2 Hfr2 FR2 Hwf2 Hw2 Hdir2 Hfc.
  cw_laws.
  pose proof (Hstk_nn FGz_comp) as Hsn_c. pose proof (Hstk_nn FGz_zero) as Hsn_z.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof Hw2 as (Hmw2 & Efd2 & Hfresh2 & Hmsg2 & Hout2 & Hsrc2 & Hroom2).
  destruct (wfin0_rel st m1 file g1 Hwf2) as [[Hfile2 Hrelt] [Hgok2 _]].
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  assert (Hain2 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh2 Es) as [Ea _]; lia|].
    destruct (Hsrc2 N0) as [off Eoff].
    destruct Hrelt as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                       & pad02 & pad12 & p12 & p22 & _ & _ & _ & Hmem2 & _).
    destruct Hmem2 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom2 Ns). unfold in_off in Hroom2. rewrite Eoff in Hroom2. lia. }
  assert (Hwr1 : wr_ok st (g_fd g1)) by (rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 (Hwok g0 eq_refl Hmw0))).
  eapply implM_post_evt_c3.
  { destruct Hwf2 as [Hf2| [Hfe2 Hfin2]].
    - pose proof (gz_comp_stmtE_0 usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                    iblocks env frame wr_ok wr_refused Hcomp g1 file Z_FINISH) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC.
      + unfold Z_FINISH, Z_BLOCK. lia.
      + exact Hmw2.
      + exact Hfresh2.
      + exact Hmsg2.
      + exact Hout2.
      + exact Hain2.
      + exact Henv2.
      + split; [split; [exact Hf2 | reflexivity] |]. split; [rewrite gzw_wz; reflexivity|].
        split; [exact Hwr1|].
        intros bs off ua Eu Ha. destruct (Hsrc2 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
      + rewrite Esp. lia.
      + rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      + exact Hfc.
    - pose proof (HcompF g1 file) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
      eapply HC.
      + exact Hmw2.
      + exact Hfresh2.
      + exact Hmsg2.
      + exact Hout2.
      + exact (Hfin2 g1 eq_refl).
      + exact Henv2.
      + split; [exact Hfe2|]. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity| exact Hwr1].
      + rewrite Esp. lia.
      + rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      + exact Hfc. }
  intros [g2 r2] st2 ms2 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
  subst ms2. destruct HR3 as (Hok3 & Hokm3 & Eseek3 & Hwb3 & Hused3 & Hr01 & _ & _ & _ & _ & _).
  cbn [fst snd] in *.
  destruct (cw_call_step c s st st2 m _ m3 sp _ ra s0 s1 Hfr2 Hfr3 FR2 Esp) as (Hfr4 & FR4).
  assert (HX : e0 = gzw r2 /\ wfin0 st2 m3 file (Some g2) /\ fresh_ok g2 /\ msg_ok g2 /\ out_ok g2).
  { destruct Hr01 as [Er|Er].
    - destruct (Hok3 Er) as ((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3).
      split; [exact He0|]. split; [left; exact Hf3|]. exact (conj Hfr3' (conj Hmsg3 Hout3)).
    - destruct (Hokm3 Er) as (((He0 & Hfe3) & Hfr3' & Hmsg3 & Hout3) & _ & Hfin3).
      split; [exact He0|].
      split.
      + unfold comp_fin in Hfin3. cbn [fst] in Hfin3.
        destruct Hfin3 as [Hgz| [_ Ha3]]; [left; exact Hgz|].
        right. split; [exact Hfe3|]. intros g' E. injection E as <-. exact Ha3.
      + exact (conj Hfr3' (conj Hmsg3 Hout3)). }
  destruct HX as (He0 & Hwf3 & Hfr3' & Hmsg3 & Hout3).
  pose proof (proj2 Hfr3') as Hdir3.
  assert (Hw3 : cw_wk g0 g2)
    by (eapply (cw_wk_back g0 g1 g2); [exact Hw2 | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3]).
  rewrite gzw_wz in He0. subst e0.
  destruct (wfin0_rel st2 m3 file g2 Hwf3) as [[Hfile3 Hrel3] [Hgok3 [Hnz3 Hhi3]]].
  unfold GZ_STATE_SIZE in Hhi3.
  pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
  destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                     & pad03 & pad13 & p13 & p23 & Hhead3 & _).
  unfold gz_head in Hhead3.
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as MI3.
  destruct HRET as [-> | ->]; destruct Hr01 as [Er|Er]; rewrite Er.
  - replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
    split; [|exact Hrv1].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hwf3|]. split; [exact Hw3|]. exact Hdir3.
  - replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    zstep. rewrite sx32_wz by lia.
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (-1 =? -1) with true. cbv iota.
    split; [|unfold in_int; lia].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hwf3|]. split; [exact Hw3|]. exact Hdir3.
  - replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xec)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xec)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
    split; [|exact Hrv1].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hwf3|]. split; [exact Hw3|]. exact Hdir3.
  - replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xec)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0xec)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    zstep. zstep. rewrite sx32_wz by lia.
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (-1 =? -1) with true. cbv iota.
    split; [|unfold in_int; lia].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hwf3|]. split; [exact Hw3|]. exact Hdir3.
Qed.

Local Notation wstale' := (wstale usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks wr_refused).
Local Notation gzfe_frame_s' :=
  (gzfe_frame_s_u addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame).

(**      (g-residue): gzclose_w on a stale handle (a large gzfwrite / gzputs whose write lps refused left its
    caller's buffer stale): no seek pending; gz_comp(Z_FINISH) at [gz_comp_stmtEs] retries the refused write, which
    is refused again (-1, err set: the result is the handle's err); then the tail at gzf_e's stream relation. *)
Lemma gzclose_w_okE_s : forall (f : option G) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
  gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame FGzclose_w f (gzclose_w gops gfuel f) [] fst
    (fun _ s m sp a0 _ _ _ _ _ _ _ =>
       (wstale' s m file f /\ forall g, f = Some g -> fresh_ok g /\ msg_ok g /\ out_ok g)
       /\ a0 = wz file /\ wr_okf wr_ok s f /\ stale_src_ok usegs m sp file f)
    (fun r s' m' a0' => res_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0'
                        /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).
Proof.
  intros f file Hroom Hmw_all. unfold gz_contract, call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (((Hfe & Hsth) & Hhf) & Ha0 & Hwok & Hssrc) Hlo Hsp Hfc.
  subst a0.
  unfold gzio_pc_u. cw_laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof (keep_intro _ Hfe) as Kf. clear Hfe.
  pose proof (keep_intro _ Henv) as KHenv.
  (* the frame, pushed first; its stores stay in its own 32 bytes (direct mode's buffer may lie below the stack) *)
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU2.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 4 zstep.
  unfold keep in Kf, KHenv.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf1 : gzfe' s mm file f);
    [ eapply gzfe_frame_s';
        [exact Kf | intros g' E; exact (proj1 (Hsth g' E)) | exact MU | exact WM | apply stack_disj_c3; exact Hssep]
    | ];
    assert (Henv1 : env c s mm (own f) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo KHenv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hown_e : env c s mm (own f) sp tp lo /\ frame c s s m mm sp []);
    [ eapply (Lown c s m mm (own f) sp tp lo KHenv);
      [ eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ]
  end.
  clear MU KHenv Kf.
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    assert (Hfile : file = 0) by (destruct Hf1 as [Hfile _]; exact Hfile).
    subst file.
    zstep. zstep. zstep. first [if_lit | cbr K].
    do 5 zstep.
    ileave. unfold gzclose_w. apply cw_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact (proj1 Hown_e)|]. split; [exact (proj2 Hown_e)|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity] | exact I]|].
    split; [unfold Z_STREAM_ERROR; lia | reflexivity]. }
  (* the stale handle *)
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile Hrel] Hok].
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof (Hmw_all g eq_refl) as Hmw.
  assert (Hmw' : g_mode g = 31153) by (rewrite Hmw; reflexivity).
  destruct (Hsth g eq_refl) as (Hsh & Hsz & Hstk & Hsk0 & Hain31 & _).
  destruct (Hhf g eq_refl) as (Hfresh & Hmsg & Hout).
  pose proof Hssep as Hss1. cbn [owned gz_allocs fp_of map] in Hss1. apply Forall_inv in Hss1. cbn [fst snd] in Hss1.
  rewrite <- Hfile in Hss1. unfold GZ_STATE_SIZE in Hss1.
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  (* zlib 1.4: [skip] is always the model's (gz_fields), and the code tests it: ld 112(s0); beqz *)
  pose proof Hfields as (_ & _ & _ & _ & _ & Hfskip & _). subst skip.
  clear Hzs Hfields Hmem Hz.
  unfold gz_head in Hhead.
  (* a stale handle has no seek, so (1.4's seek law) no skip *)
  assert (Hskip0 : g_skip g = 0).
  { pose proof (gz_ok_seek _ Hgok) as Es. rewrite Hsk0 in Es.
    destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; [exact E | discriminate]. }
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
  zstep. zstep. zstep. cbr K0. zstep. zstep. ubr KA.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. cbr K1.
  ileave.
  unfold gzclose_w. replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  rewrite gbind_mbind.
  match goal with |- implM _ _ _ ?P _ => set (QQ := P) end.
  match goal with |- implM _ (mbind _ ?k) _ _ _ => set (KJ := k) end.
  pose (QJ := fun r s' ms' => implM usegs (KJ r) s' QQ ms').
  apply implM_bind with (Q1 := QJ); [| intros r s' ms' Hr; exact Hr].
  (* no seek pending (a stale handle's): ld a0,112(s0); beqz a0 *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. brf Kk.
  2:{ exfalso. exact (Kk Hskip0). }
  ileave. unfold gz_seek_pending.
  replace (negb (g_skip g =? 0)) with false by (rewrite Hskip0; reflexivity).
  rewrite gret_mret. apply implM_ret. apply evt_done. unfold QJ. cbv beta. unfold KJ.
  lazymatch goal with |- implM ?sg ?cq ?sq ?Qx ?msq =>
    let cq' := eval cbv beta iota zeta in cq in change (implM sg cq' sq Qx msq) end.
  rewrite gbind_mbind.
  match goal with |- implM _ (mbind _ ?k) _ _ _ => set (KC := k) end.
  pose (QC := fun r s' ms' => implM usegs (KC r) s' QQ ms').
  apply implM_bind with (Q1 := QC); [| intros r s' ms' Hr; exact Hr].
  (* s1 = 0; gz_comp(state, Z_FINISH) *)
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. zstep.
  ileave.
  eapply implM_post_evt_c3.
  { pose proof (HcompS g file) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
    eapply HC.
    - exact Hmw.
    - exact Hfresh.
    - exact Hmsg.
    - exact Hout.
    - exact Hsz.
    - exact Hsh.
    - exact Hain31.
    - exact Henv1.
    - split; [unfold keep in Kf1; exact Kf1|]. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (Hwok g eq_refl Hmw)|]. split; [exact Hstk|].
      intros Hdn w0 Hni0.
      assert (Hnim : bytes_at usegs m (file + GZ_OFF_STRM) (le8 w0)).
      { eapply bytes_at_agree; [exact Hni0|]. intros x Hx. rewrite length_le8 in Hx. unfold GZ_OFF_STRM in Hx.
        first [apply MU2 | symmetry; apply MU2]. cbn [outside]. split; [| exact I]. lia. }
      (* F3 (a'): the stale range inside user space, read off the next_in cell gzclose_w's frame keeps *)
      exact (Hssrc g eq_refl Hsh Hdn w0 Hnim).
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [g2 r2] st2 ms2 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
  subst ms2. destruct HR3 as (Er2 & Hrw3 & Herr3 & Eseek3 & Hwb3 & Hused3 & Esz3 & Expos3 & Edir3).
  cbn [fst snd] in *. subst r2.
  destruct (cw_call_step c s s st2 m _ m3 sp _ ra s0 s1 Hfr1 Hfr3 FR Esp) as (Hfr4 & FR4).
  destruct Hrw3 as ((He0 & Hf3) & Hfresh3 & Hmsg3 & Hout3).
  cbn [fst snd] in Hf3, Hfresh3, Hmsg3, Hout3, He0, Herr3.
  rewrite gzw_wz in He0. subst e0.
  pose proof Hf3 as Hf3c. destruct Hf3c as [[Hfile3 Hrel3] Hok3].
  destruct (Hok3 g2 eq_refl) as [Hgok3 [Hnz3 Hhi3]]. unfold GZ_STATE_SIZE in Hhi3.
  pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
  pose proof Hrel3 as Hrel3c.
  destruct Hrel3c as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                     & pad03 & pad13 & p13 & p23 & Hhead3 & _ & _ & _ & _ & Hdisj3 & Hrng3).
  unfold gz_head in Hhead3.
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as MI3.
  replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z))) with (wz (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z)) by (apply bv_eq; vm_compute; reflexivity).
  (* -1: s1 = the handle's err, on to 0x18608 *)
  zstep. zstep. first [if_lit | brf Kr].
  zstep. rewrite sx32_wz by (unfold in_int in *; lia).
  apply evt_done. unfold QC. cbv beta. unfold KC.
  lazymatch goal with |- implM ?sg ?cq ?sq ?Qx ?msq =>
    let cq' := eval cbv beta iota zeta in cq in change (implM sg cq' sq Qx msq) end.
  change (-1 =? -1) with true.
  lazymatch goal with |- implM ?sg ?cq ?sq ?Qx ?msq =>
    let cq' := eval cbv iota in cq in change (implM sg cq' sq Qx msq) end.
  rewrite Hfile3 in Hrel3.
  try (replace (Z_to_bv 64 (g_err g2)) with (gzw (g_err g2)) by (rewrite gzw_wz; reflexivity)).
  replace (wz file) with (wz (addr (g_self g2))) by (rewrite Hfile3; reflexivity).
  eapply cw_tail_ok with (g := g2) (OE := own (Some g));
    [ exact Henv | exact Hlo | exact Hsp | exact Hlo0 | first [assumption | (unfold in_int; lia)] | exact Hgok3
    | rewrite <- Hfile3; exact Hnz3 | rewrite <- Hfile3; exact Hhi3 | exact Hdisj3 | exact Hrng3 | exact Hmsg3
    | split; [exact Henv3| split; [exact Hfr4| exact FR4]] | exact Hrel3 | exact Hfresh3 | exact (proj2 Hfresh3)
    | exact Hfc3 ].
Qed.

Theorem gzclose_w_okE :
  gzclose_w_stmtE usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok wr_refused.
Proof.
  unfold gzclose_w_stmtE. intros f file Hroom Hmw_all.
  pose proof (gzclose_w_okE_s f file Hroom Hmw_all) as HS. unfold gz_contract, call_contract in HS |- *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hcl & Ha0 & Hwok & Hssrc) Hlo Hsp Hfc.
  unfold wclose_ok in Hcl. apply or_assoc in Hcl. destruct Hcl as [Hcl | Hstl].
  2:{ (*       the stale handle *)
      exact (HS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m c s lo Henv (conj Hstl (conj Ha0 (conj Hwok Hssrc))) Hlo Hsp Hfc). }
  clear HS Hssrc.
  subst a0.
  (* both kinds of handle: at [wfin], with the internal calls' handle facts *)
  assert (Hwf0 : wfin' s m file f /\ forall g, f = Some g -> cw_wk g g /\ dir1 g).
  { destruct Hcl as [[Hf Hapi]| [Hwf Hhf]].
    - split; [left; exact Hf|]. intros g E. destruct (Hapi g E) as (Hsrc & Hwa & _).
      destruct (Hwa (Hmw_all g E)) as (Hfr & Hrm & _ & Hmsg & Hout & _).
      split; [| exact (proj2 Hfr)].
      split; [exact (Hmw_all g E)|]. split; [reflexivity|]. split; [exact Hfr|]. split; [exact Hmsg|].
      split; [exact Hout|]. split; [exact Hsrc| exact Hrm].
    - split; [exact Hwf|]. intros g E. destruct (Hhf g E) as (Hfr & Hmsg & Hout & Hsrc & Hrm).
      split; [| exact (proj2 Hfr)].
      split; [exact (Hmw_all g E)|]. split; [reflexivity|]. split; [exact Hfr|]. split; [exact Hmsg|].
      split; [exact Hout|]. split; [exact Hsrc| exact Hrm]. }
  clear Hcl. destruct Hwf0 as [Hwf Hcw].
  unfold gzio_pc_u. cw_laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof (keep_intro _ Hwf) as Kf. clear Hwf.
  pose proof (keep_intro _ Henv) as KHenv.
  (* the frame, pushed first *)
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 4 zstep.
  unfold keep in Kf, KHenv.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf1 : wfin' s mm file f);
    [ eapply wfin_frame';
        [exact Kf | intros g' E; exact (cw_wk_src g' g' (proj1 (Hcw g' E))) | exact MU | exact WM
        | apply stack_disj_c3; exact Hssep]
    | ];
    assert (Henv1 : env c s mm (own f) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo KHenv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hown_e : env c s mm (own f) sp tp lo /\ frame c s s m mm sp []);
    [ eapply (Lown c s m mm (own f) sp tp lo KHenv);
      [ eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ]
  end.
  clear MU WM KHenv Kf.
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    assert (Hfile : file = 0) by (destruct Hf1 as [[Hfile _]| [[Hfile _] _]]; exact Hfile).
    subst file.
    zstep. zstep. zstep. first [if_lit | cbr K].
    do 5 zstep.
    ileave. unfold gzclose_w. apply cw_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact (proj1 Hown_e)|]. split; [exact (proj2 Hown_e)|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity] | exact I]|].
    split; [unfold Z_STREAM_ERROR; lia | reflexivity]. }
  (* a handle *)
  destruct (wfin_rel' s _ file g Hf1) as [[Hfile Hrel] [Hgok [Hnz Hhi]]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof (Hmw_all g eq_refl) as Hmw.
  assert (Hmw' : g_mode g = 31153) by (rewrite Hmw; reflexivity).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  (* zlib 1.4: [skip] is always the model's (gz_fields), and the code tests it: ld 112(s0); beqz *)
  pose proof Hfields as (_ & _ & _ & _ & _ & Hfskip & _). subst skip.
  clear Hzs Hfields Hmem Hz.
  unfold gz_head in Hhead.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
  zstep. zstep. zstep. cbr K0. zstep. zstep. ubr KA.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. cbr K1.
  destruct (Hcw g eq_refl) as (Hw0 & Hdir0).
  pose proof Hw0 as (_ & _ & Hfresh & Hmsg & Hout & Hsrc & Hroom0).
  ileave.
  unfold gzclose_w. replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := cw_J ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g).
  { (* the pending seek: gz_zero *)
    unfold implM. apply impl_from_evt.
    zstep. zstep. brf Kk.
    - (* no seek pending (skip = 0): 0x188ac *)
      ileave. unfold gz_seek_pending.
      replace (negb (g_skip g =? 0)) with false by (rewrite Kk; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold cw_J. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      unfold cw_at. do 22 eexists. split; [reflexivity|].
      split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [unfold keep in Kf1; apply wfin0_of; exact Kf1|]. split; [exact Hw0|]. exact Hdir0.
    - (* a seek pending (skip <> 0): gz_zero(state), 1.4's one-argument form, on the handle as it is; it is live,
         since a finished one has no seek and 1.4's ghost seek follows skip *)
      zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk).
      assert (Kk0 : g_seek g <> 0).
      { rewrite (gz_ok_seek _ Hgok). destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; [contradiction | discriminate]. }
      unfold keep in Kf1.
      destruct Kf1 as [Hgzf| [_ Hfin]]; [| exfalso; exact (Kk0 (proj2 (Hfin g eq_refl)))].
      assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
      { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
          by (symmetry; apply Z.eqb_neq; exact Kk0). cbv iota in Hr. lia. }
      eapply implM_post_evt_c3.
      { pose proof (Hzero g file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
        eapply HZ.
        - pose proof Hgok as Hgsk. unfold gz_ok in Hgsk.
          destruct Hgsk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _). lia.
        - exact Hmw.
        - exact Hrm.
        - exact Hfresh.
        - exact Hmsg.
        - exact Hout.
        - exact Hsrc.
        - exact Hroom0.
        - exact Henv1.
        - split; [split; [exact Hgzf | reflexivity] |]. exact (Hwok g eq_refl Hmw).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc. }
      intros r st' ms' Hpost.
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (Hok3 & Hokm3 & Eseek3 & Hwb3 & Hused3 & Hr01 & _ & _ & _ & _ & _).
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gzclose_w + 0x44)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_gzclose_w + 0x44)%Z)) by (apply bv_eq; vm_compute; reflexivity).
      destruct (cw_call_step c s s st' m _ m3 sp _ ra s0 s1 Hfr1 Hfr3 FR Esp) as (Hfr4 & FR4).
      assert (HX : e0 = gzw (snd r) /\ gzf' st' m3 file (Some (fst r)) /\ fresh_ok (fst r) /\ msg_ok (fst r)
                   /\ out_ok (fst r)).
      { destruct Hr01 as [Er|Er].
        - destruct (Hok3 Er) as ((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3).
          exact (conj He0 (conj Hf3 (conj Hfr3' (conj Hmsg3 Hout3)))).
        - destruct (Hokm3 Er) as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & _).
          exact (conj He0 (conj Hf3 (conj Hfr3' (conj Hmsg3 Hout3)))). }
      destruct HX as (He0 & Hf3 & Hfr3' & Hmsg3 & Hout3).
      pose proof (proj2 Hfr3') as Hdir3.
      assert (Hw3 : cw_wk g (fst r))
        by (eapply (cw_wk_back g g (fst r)); [exact Hw0 | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3]).
      rewrite gzw_wz in He0. subst e0.
      destruct Hr01 as [Er|Er]; rewrite Er.
      + (* gz_zero done: 0x17514 *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold cw_J. rewrite Er. change (0 =? -1) with false. cbv iota.
        unfold cw_at. do 22 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [left; exact Hf3|]. split; [exact Hw3|]. exact Hdir3.
      + (* gz_zero failed: 0x17a24 *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold cw_J. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold cw_at. do 22 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [left; exact Hf3|]. split; [exact Hw3|]. exact Hdir3. }
  intros [g1 r1] st1 ms1 HJ1. unfold cw_J in HJ1. cbn [fst snd] in HJ1. cbv beta iota zeta.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := cw_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g
                                  (if r1 =? -1 then g_err g1 else Z_OK)).
  { destruct (r1 =? -1) eqn:E1.
    - (* gz_zero's error: s1 = err, then gz_comp *)
      destruct HJ1 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                       F2 & fc2 & m2 & jk2 & -> & Ed8 & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hdir2).
      subst q8.
      destruct (wfin0_rel st1 m2 file g1 Hf2) as [[Hfile2 Hrel2] [Hgok2 [Hnz2 Hhi2]]].
      unfold GZ_STATE_SIZE in Hhi2.
      pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                         & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & _).
      unfold gz_head in Hhead2.
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
      unfold implM. apply impl_from_evt.
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep.
      ileave.
      eapply (cw_comp_ok ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g g1 (g_err g1) (symaddr (Symbols.Ubsan.s_gzclose_w + 0xec)%Z));
        [right; reflexivity | unfold in_int; lia | exact Hlo | exact Hsp | exact Hlo0 | exact Hwok | exact Hmw
        | exact Henv2 | exact Hfr2 | exact FR2 | exact Hf2 | exact Hw2 | exact Hdir2 | exact Hfc2].
    - (* s1 = 0, then gz_comp *)
      destruct HJ1 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                       F2 & fc2 & m2 & jk2 & -> & Ed8 & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hdir2).
      subst q8.
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
      unfold implM. apply impl_from_evt.
      zstep. zstep. zstep. zstep.
      ileave.
      eapply (cw_comp_ok ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g g1 Z_OK (symaddr (Symbols.Ubsan.s_gzclose_w + 0x5c)%Z));
        [left; reflexivity | unfold in_int, Z_OK; lia | exact Hlo | exact Hsp | exact Hlo0 | exact Hwok | exact Hmw
        | exact Henv2 | exact Hfr2 | exact FR2 | exact Hf2 | exact Hw2 | exact Hdir2 | exact Hfc2]. }
  intros [g2 r2] st2 ms2 HK2. unfold cw_K in HK2. cbn [fst snd] in HK2. cbv beta iota zeta.
  destruct HK2 as [HK2 Hrv2].
  destruct HK2 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                   F2 & fc2 & m2 & jk2 & -> & (Ed8 & Ed9) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hdir2).
  subst q8 q9.
  destruct (wfin0_rel st2 m2 file g2 Hf2) as [[Hfile2 _] [Hgok2 [Hnz2 Hhi2]]].
  pose proof Hw2 as (_ & _ & Hfresh2 & Hmsg2 & _).
  assert (Hrel2 : gz_rel usegs addr zrde zri d_tin d_tout i_tin i_tout dblocks iblocks m2 file g2).
  { destruct Hf2 as [[[_ Hr] _]| [[[_ Hr] _] Hz2]].
    - eapply gz_rel_zrd_mono; [| exact Hr]. intros bq mq Sq dq Hb. exists bq. exact Hb.
    - (*       gzf_e is at gz_rel_e; nothing is pending, so not stale *)
      pose proof (Hz2 g2 eq_refl) as Ha0.
      exact (GzStale.gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hr (GzStale.in_short_ain0 g2 Ha0)). }
  pose proof Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & _ & _ & _ & _ & _ & Hdisj2 & Hrng2).
  rewrite Hfile2 in Hrel2.
  replace (wz file) with (wz (addr (g_self g2))) by (rewrite Hfile2; reflexivity).
  eapply cw_tail_ok with (g := g2) (OE := own (Some g)) (jk := jk2);
    [ exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hrv2 | exact Hgok2 | rewrite <- Hfile2; exact Hnz2
    | rewrite <- Hfile2; exact Hhi2 | exact Hdisj2 | exact Hrng2 | exact Hmsg2
    | split; [exact Henv2| split; [exact Hfr2| exact FR2]] | exact (GzStale.gz_rel_to_e _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel2)
    | exact Hfresh2 | exact Hdir2 | exact Hfc2 ].
Qed.

End CW.
