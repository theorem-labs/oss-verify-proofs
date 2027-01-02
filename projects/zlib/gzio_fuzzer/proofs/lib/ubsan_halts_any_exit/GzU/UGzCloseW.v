(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzCloseW — on the UBSan image ([usegs]), ported from GzC2W.PGzCloseW — gzclose_w's contract on gzio_fuzzer's image (c2, wrappers)

    gzclose_w (gzio 0x185a0) pushes its 32-byte frame (ra, s0, s1) first.  NULL returns Z_STREAM_ERROR (a
    handle that is not writing too, which the statement excludes).  A pending seek runs gz_zero, whose error
    makes the result the handle's err; then gz_comp(state, Z_FINISH), whose error does the same; with buffers,
    deflateEnd and free(out) (unless direct) and free(in); then gz_error(state, Z_OK, NULL), free(path),
    close(fd) (Z_ERRNO if it failed) and free(state).  The theorem is [GzContracts.gzclose_w_stmt] itself
    ([gzclose_w_ok]).  The callees: gz_zero and gz_comp by [GzContracts.gz_zero_stmt] / [gz_comp_stmt] (what the
    instance proves: projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzOblW.v), [GzDeflCalls.dend_spec], [GzCallees.free_spec], [GzContracts.gz_error_stmt2]
    and [close_wr_spec] below; the write fd's [wr_ok] reaches gz_comp's state by [GzEnvLaws.law_wr_frame].  Only
    GzContracts' definitions are used, so the file does not depend on C2WStmts or PGzFlush. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzPrintf.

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
Hypothesis Halign : law_owned_align addr env.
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

(** The fields' C ranges survive clearing [seek] (as [PGzFlush.gz_ok_seek0_c2w]). *)

(** A writing handle with the API invariant is [api_ok] again from what an internal call gives back (as
    [PGzFlush.api_of_w], over [GzContracts.room_ok]). *)
Lemma cw_api_of_w : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  (s_ain (g_strm g) <> 0 -> in_off g = 0) -> src_in g -> size_want g -> api_ok (Some g).
Proof.
  intros ptr DS IS g Hm Hfr Hmsg Hout Hsrc Hroom Hflat Hsi Hsw g' E. injection E as <-.
  split; [exact Hsrc|]. split.
  - intros _. split; [exact Hfr|]. split; [exact Hroom|]. split; [exact Hsi|].
    split; [exact Hmsg| split; [exact Hout| split; [exact Hflat | exact Hsw]]].
  - intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.
Definition cw_wok {ptr DS IS : Type} (g0 g' : gzst ptr DS IS) : Prop :=
  api_ok (Some g') /\ g_mode g' = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g' = g_fd g0
  /\ gz_used g' <= gz_used g0 + g_skip g0.
Lemma cw_wok_back : forall {ptr DS IS : Type} (g0 g g' : gzst ptr DS IS),
  cw_wok g0 g -> fresh_ok g' -> msg_ok g' -> out_ok g' -> w_back g g' -> gz_used g' <= gz_used g0 + g_skip g0 ->
  ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm g') <> 0 -> in_off g' = 0) -> cw_wok g0 g'.
Proof.
  intros ptr DS IS g0 g g' (Hapi & Emd & Hmw & Efd & Hu) Hfr Hmsg Hout (Emd' & Efd' & Hsr & Hsi & Hsw) Hu' Hfb.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa (eq_trans Emd Hmw)) as (_ & Hroom & Hsrc0 & _ & _ & Hflat & Hsz0).
  destruct (Hsr Hsrc Hroom) as [Hsrc' Hroom'].
  split; [apply cw_api_of_w; [rewrite Emd', Emd; exact Hmw | exact Hfr | exact Hmsg | exact Hout | exact Hsrc'
                             | exact Hroom' | exact (Hfb Hflat) | exact (Hsi Hsrc0) | exact (Hsw Hsz0)]|].
  split; [rewrite Emd'; exact Emd|]. split; [exact Hmw|]. split; [rewrite Efd'; exact Efd|]. lia.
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
    since [GzRel.gz_owned] counts both once size <> 0.  It is [GzContracts.fresh_ok]'s second part,
    so the callees' statements need not carry it: it follows from their [fresh_ok]. *)
Definition dir1 (g : G) : Prop := g_direct g <> 0 -> b_ptr (g_out g) = None /\ s_z (g_strm g) = ZNone.

(** [GzContracts.gzclose_w_stmt], unfolded. *)
Definition gzclose_w_d : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) -> api_ok f ->
  gz_contract usegs gzio_pc_u stack_of dblocks iblocks env frame FGzclose_w f (gzclose_w gops gfuel f) [] fst
    (fun c s m _ a0 _ _ _ _ _ _ _ => at_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0
                                     /\ wr_okf wr_ok s f)
    (fun r s' m' a0' => res_file usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0'
                        /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).

Hypothesis Hzero : gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
Hypothesis Hcomp : gz_comp_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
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
Local Notation own := (owned dblocks iblocks).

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
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma cw_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** Back to [implM] after machine steps, when the stepper has beta-reduced the post (a lambda continuation). *)
Lemma cw_implM_into : forall {A} (c : @M St A) s (Q : A -> St -> machine_state -> Prop) ms,
  implM usegs c s Q ms -> ITree.impl usegs (Nodes.at_node usegs) (c s) (ITree.epost (fun p => Q (fst p) (snd p))) ms.
Proof using. intros A c s Q ms H. exact H. Qed.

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
Proof using Hlo0 HlenE lo Hstk_zero Hstk_nn stack_of. pose proof (Hstk_nn FGz_zero). apply sp_minus_c3. lia. Qed.

Lemma cw_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof using Hlo0 HspE HlenE lo Hstk_zero Hstk_nn stack_of.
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
Proof using Hlo0 HlenE Hstk_zero Hstk_nn Hlaws client addr stack_of.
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
    (MS (mkR (wz 0x1f2e0) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) (wz (cw_rc rr))
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f2e0) fc None m (seg_rom usegs)).
Proof using Hrv Hlo0 HspE HlenE HenvE OE Hstk_free Hstk_zero Hstk_nn FREE Hlaws client cstack_of stack_of gbind_mbind gret_mret.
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
  { change (wz 163512) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv | cbv beta; reflexivity | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. apply cw_gret.
  replace (ret_pc (wz 127732)) with (wz 127732) by (apply bv_eq; vm_compute; reflexivity).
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
Proof using.
  intros K m m' B cs lo' hi' Hc Hk Hin H1 H2. eapply rw_cells_agree; [exact Hc|].
  eapply keeps_agree_iv; [exact Hk| exact Hin| exact H1| exact H2].
Qed.

(** The path's bytes, which gz_error reads. *)
Definition cw_pm (m : mem) : Prop := u8arr usegs m PP (gz_bytes (snd (g_path g) ++ [0])).

Lemma cw_pm_keeps : forall m m' K, cw_pm m -> keeps usegs K m m' -> In (PP, PP + PN) K -> cw_pm m'.
Proof using sp.
  intros m m' K Hp HK Hin. unfold cw_pm in *. eapply GzCall.u8arr_agree; [exact Hp|].
  eapply keeps_agree_iv; [exact HK| exact Hin| lia|].
  unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
Qed.

Lemma cw_pm_munch : forall m m' W, cw_pm m -> munch W m m' -> wmono usegs m m' -> disjoint_from W PP PN -> cw_pm m'.
Proof using sp.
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
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1).

(** free(path) returned: close(fd), then [cw_s6]. *)
Lemma cw_s5 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m [(g_self g, GZ_STATE_SIZE)] -> rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (gbind gops (c_close gops (g_fd g)) (fun rr =>
                 gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, cw_val rv rr)))) st Q
    (MS (mkR (wz 0x1f2d8) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f2d8) fc None m (seg_rom usegs)).
Proof using Hgok Hrv Hlo0 HspE HlenE HenvE OE Hstk_close Hstk_free Hstk_zero Hstk_nn CLOSE FREE Hlaws client cstack_of stack_of gbind_mbind gret_mret.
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
  { change (wz 195380) with (wz (gzio_callee_pc_u CClose)).
    eapply CC; [exact Henv | cbv beta; rewrite gzw_wz; reflexivity | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc]. }
  intros rr st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  cbv beta. replace (ret_pc (wz 127712)) with (wz 127712) by (apply bv_eq; vm_compute; reflexivity).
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
    (MS (mkR (wz 0x1f2d0) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f2d0) fc None m (seg_rom usegs)).
Proof using Hgok Hrv Hlo0 HspE HlenE HenvE OE Hstk_close Hstk_free Hstk_zero Hstk_nn CLOSE FREE Hlaws client cstack_of stack_of gbind_mbind gret_mret.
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
  { change (wz 163512) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv | cbv beta; reflexivity | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz 127704)) with (wz 127704) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH.
  assert (GH2 : rw_cells usegs m2 A (hde h e)).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  exact (cw_s5 h e st2 m2 F2 fc2 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 GH2 Hfc2).
Qed.

(** The head as the handle has it. *)
Local Notation hd0 := (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1).

(** At 0x18630: gz_error(state, Z_OK, NULL), then [cw_s4]. *)
Lemma cw_s3 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rw_cells usegs m A hd0 -> cw_pm m -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f2c0) fc None m (seg_rom usegs)).
Proof using Hmsgok Hrng Hdisj HAhi HA0 Hgok Hrv Hlo0 HspE HlenE HenvE OE Hstk_close Hstk_free Hstk_err Hstk_zero Hstk_nn ERR CLOSE FREE Hlaws client cstack_of stack_of gbind_mbind gret_mret.
  intros st m F fc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv GH PM Hfc. cw_laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI. pose proof cw_sp' as Esp.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25).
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
                ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi (proj1 Ok25) (or_introl eq_refl) HOr Hmsgok Hmr) as EC.
  cbv zeta in EC. unfold call_contract in EC.
  unfold implM. apply impl_from_evt.
  zstep. zstep. zstep. zstep.
  ileave. apply cw_gbind.
  eapply implM_mono.
  { change (wz 97420) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite cw_sp'; lia| exact cw_sp_mod| exact Hfc].
    cbv beta iota. split; [exact GH|]. split; [exact (conj (proj1 PM) Ok24)|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
  destruct Herr' as (have' & err' & msg' & -> & _ & _).
  pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
  cbv beta. replace (ret_pc (wz 127696)) with (wz 127696) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  exact (cw_s4 have' err' st2 m2 F2 fc2 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 Hinv2 GH2 Hfc2).
Qed.

(** At 0x18628 (free(out) returned, or a direct handle): free(in), then [cw_s3]. *)
Lemma cw_s1 : forall (pi : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  inp = addr pi ->
  cw_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rw_cells usegs m A hd0 -> cw_pm m -> frm0 fc ->
  implM usegs (gfree gops (Some pi)) st
    (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q ms')
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f2b8) fc None m (seg_rom usegs)).
Proof using Hmsgok Hrng Hdisj HAhi HA0 Hgok Hrv Hlo0 HspE HlenE HenvE OE Hstk_close Hstk_free Hstk_err Hstk_zero Hstk_nn ERR CLOSE FREE Hlaws client cstack_of stack_of gbind_mbind gret_mret.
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
  { change (wz 163512) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv| cbv beta; rewrite Einp; reflexivity| rewrite cw_sp'; lia| exact cw_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz 127680)) with (wz 127680) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH, KPM.
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold head_cells. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : cw_pm m2).
  { eapply cw_pm_keeps; [exact KPM| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. left. reflexivity. }
  exact (cw_s3 st2 m2 F2 fc2 (wz 127680) v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 GH2 PM2 Hfc2).
Qed.

(** deflateEnd returned (0x18620): free(out), then [cw_s1]. *)
Lemma cw_s0 : forall (pi po : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  inp = addr pi -> outp = addr po ->
  cw_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), PN) :: msg_allocs g) ->
  rw_cells usegs m A hd0 -> cw_pm m -> frm0 fc ->
  implM usegs (gfree gops (Some po)) st
    (fun _ st1 ms1 => implM usegs (gfree gops (Some pi)) st1
       (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q ms') ms1)
    (MS (mkR (wz 0x1f2b0) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f2b0) fc None m (seg_rom usegs)).
Proof using Hmsgok Hrng Hdisj HAhi HA0 Hgok Hrv Hlo0 HspE HlenE HenvE OE Hstk_close Hstk_free Hstk_err Hstk_zero Hstk_nn ERR CLOSE FREE Hlaws client cstack_of stack_of gbind_mbind gret_mret.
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
  { change (wz 163512) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv| cbv beta; rewrite Eoutp; reflexivity| rewrite cw_sp'; lia| exact cw_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz 127672)) with (wz 127672) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (cw_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as Hinv2.
  unfold keep in KGH, KPM.
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply cw_keeps_cells; [exact KGH| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. unfold head_cells. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : cw_pm m2).
  { eapply cw_pm_keeps; [exact KPM| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. right. left. reflexivity. }
  exact (cw_s1 pi st2 m2 F2 fc2 (wz 127672) v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Einp Hinv2 GH2 PM2 Hfc2).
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
Proof using gbind_mbind gret_mret.
  intros s Q' ms Hsz H. unfold cw_tail. rewrite Hsz. cbv iota.
  replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
  apply cw_gbind. apply cw_gret. exact H.
Qed.

Lemma cw_model_dir : forall (pi : ptr) s Q' ms, g_size g <> 0 -> g_direct g <> 0 -> b_ptr (g_in g) = Some pi ->
  evt usegs (fun ms' => implM usegs (gfree gops (Some pi)) s
                          (fun _ st' ms'' => implM usegs (gbind gops (gz_error gops g Z_OK None) cw_tail2) st' Q' ms'')
                          ms') ms ->
  implM usegs cw_tail s Q' ms.
Proof using gbind_mbind gret_mret.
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
Proof using gbind_mbind gret_mret.
  intros pi po d s Q' ms Hsz Hd Ez Ein Eout H. unfold cw_tail.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
  rewrite Hd, Ez, Ein, Eout. cbv iota. replace (0 =? 0) with true by reflexivity. cbv iota.
  apply cw_gbind. apply cw_gbind. apply cw_gbind. apply cw_gbind.
  eapply implM_mono; [exact H|]. intros u st1 ms1 H1. cbv beta. apply cw_gret. apply evt_done. exact H1.
Qed.

Lemma cw_model_unr : forall s Q' ms, g_size g <> 0 -> g_direct g = 0 -> (forall d, s_z (g_strm g) <> ZDef d) ->
  implM usegs cw_tail s Q' ms.
Proof using gunr_munr gbind_mbind.
  intros s Q' ms Hsz Hd Hz. unfold cw_tail.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
  rewrite Hd. cbv iota. replace (0 =? 0) with true by reflexivity. cbv iota.
  destruct (s_z (g_strm g)) as [|d|i] eqn:Ez; [| exfalso; exact (Hz d eq_refl)|];
    apply cw_gbind; apply cw_gbind; apply cw_gbind; rewrite gunr_munr; apply implM_unr.
Qed.

(** At 0x18608 (gz_comp returned, gzclose_w's result in s1): deflateEnd and free(out) unless direct, free(in)
    with buffers, then [cw_s3]. *)
Lemma cw_tail_ok : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cw_inv st m (own (Some g)) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g ->
  fresh_ok g ->
  (g_direct g <> 0 -> b_ptr (g_out g) = None /\ s_z (g_strm g) = ZNone) ->
  frm0 fc ->
  implM usegs cw_tail st Q
    (MS (mkR x1 (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (gzw rv) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1f298) fc None m (seg_rom usegs)).
Proof using Hmsgok Hrng Hdisj HAhi HA0 Hgok Hrv Hlo0 HspE HlenE HenvE OE Hstk_close Hstk_dend Hstk_free Hstk_err Hstk_zero Hstk_nn ERR CLOSE FREE DEND Hlaws client cstack_of stack_of gunr_munr gbind_mbind gret_mret.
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
  unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as (ZR & Eti & Eto).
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
                (A + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to d (gz_live g) p1 p2 _ HKx HOs) as DC.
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
  { change (wz 128636) with (wz (gzio_callee_pc_u CDeflateEnd)).
    eapply DC; [exact Henv | | rewrite cw_sp'; lia | exact cw_sp_mod | exact Hfc].
    cbv beta. split; [exact KZS|]. split; [exact ZR|]. split; [reflexivity|]. exact HKo. }
  intros rc st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. replace (ret_pc (wz 127664)) with (wz 127664) by (apply bv_eq; vm_compute; reflexivity).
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
    /\ gzf' s' m' file (Some g') /\ cw_wok g0 g' /\ dir1 g'.

(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed from
    the entry, the saved registers unchanged. *)
Lemma cw_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W jk (ra s0 s1 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra].
Proof using Hlaws client.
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
Proof using Hlaws client env addr ptr.
  intros until s1. intros Hfr Hfr' FR Esp. cw_laws.
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I].
Qed.

(** After the seek check (and gz_zero): at 0x1e9ec after gz_zero's error, else at 0x185ec; s0 the handle. *)
Definition cw_J (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then cw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f30c
                        (fun r8 _ _ _ _ => r8 = wz file) (fst r) s' ms'
  else cw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f27c
         (fun r8 _ _ _ _ => r8 = wz file) (fst r) s' ms'.

(** After gz_comp: at 0x18608, s0 the handle, s1 gzclose_w's result so far (the handle's err after gz_comp's
    error, else [rv1]). *)
Definition cw_K (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (rv1 : Z) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  cw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1f298
    (fun r8 r9 _ _ _ => r8 = wz file /\ r9 = gzw (if snd r =? -1 then g_err (fst r) else rv1)) (fst r) s' ms'
  /\ in_int (if snd r =? -1 then g_err (fst r) else rv1).

(** gz_comp(state, Z_FINISH), called with s1 = [rv1] and returning to [RET], then on to 0x18608. *)
Lemma cw_comp_ok : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (g0 g1 : G) (rv1 RET : Z) (st : St) (m1 : mem) (F : bvmap 5 word) (fc : bv 32) (jk : list byte)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  (RET = 0x1f28c \/ RET = 0x1f31c) -> in_int rv1 ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> 0 <= lo ->
  wr_okf wr_ok s (Some g0) ->
  env c st m1 (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo -> frame c s st m m1 sp [] ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  gzf' st m1 file (Some g1) -> cw_wok g0 g1 -> dir1 g1 -> frm0 fc ->
  implM usegs (gz_comp gops gfuel g1 Z_FINISH) st
    (cw_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 rv1)
    (MS (mkR (wz RET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz file) (wz rv1) (wz file) (wz 4) a2 a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x1ee08) fc None m1 (seg_rom usegs)).
Proof using Hstk_comp Hstk_zero Hstk_nn Hcomp Hwr_frame Hlaws client.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 g1 rv1 RET st m1 F fc jk
         t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HRET Hrv1 Hlo Hsp Hlo0 Hwok Henv2 Hfr2 FR2 Hf2 Hw2 Hdir2 Hfc. cw_laws.
  pose proof (Hstk_nn FGz_comp) as Hsn_c. pose proof (Hstk_nn FGz_zero) as Hsn_z.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof Hw2 as (Hapi2 & Emd2 & Hmw0 & Efd2 & Hused2).
  destruct (Hapi2 g1 eq_refl) as (Hsrc2 & Hwa2 & _).
  assert (Hmw2 : g_mode g1 = GZ_WRITE) by (rewrite Emd2; exact Hmw0).
  destruct (Hwa2 Hmw2) as (Hfresh2 & Hroom2 & _ & Hmsg2 & Hout2 & Hflat2).
  pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok2 _].
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  assert (Hain2 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh2 Es) as [Ea _]; lia|].
    destruct (Hsrc2 N0) as [off Eoff].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2
                       & pad02 & pad12 & p12 & p22 & _ & _ & _ & Hmem2 & _).
    destruct Hmem2 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom2 Ns). unfold in_off in Hroom2. rewrite Eoff in Hroom2. lia. }
  eapply implM_post_evt_c3.
  { pose proof (Hcomp g1 file Z_FINISH) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
    eapply HC.
    - unfold Z_FINISH, Z_BLOCK. lia.
    - exact Hmw2.
    - exact Hfresh2.
    - exact Hmsg2.
    - exact Hout2.
    - exact Hain2.
    - exact Henv2.
    - split; [split; [exact Hf2 | reflexivity] |]. split; [rewrite gzw_wz; reflexivity|].
      split; [rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 (Hwok g0 eq_refl Hmw0))|].
      intros bs off ua Eu Ha. destruct (Hsrc2 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc. }
  intros [g2 r2] st2 ms2 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
  subst ms2. destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & _ & _ & _ & _ & Hs03).
  cbn [fst snd] in *.
  pose proof (proj2 Hfr3') as Hdir3.
  destruct (cw_call_step c s st st2 m _ m3 sp _ ra s0 s1 Hfr2 Hfr3 FR2 Esp) as (Hfr4 & FR4).
  assert (Hw3 : cw_wok g0 g2).
  { eapply (cw_wok_back g0 g1 g2); [exact Hw2 | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3 | lia
                                   | exact (fun _ H => False_ind _ (H Hs03))]. }
  rewrite gzw_wz in He0. subst e0.
  pose proof Hf3 as Hf3c. destruct Hf3c as [[Hfile3 Hrel3] Hok3]. destruct (Hok3 g2 eq_refl) as [Hgok3 [Hnz3 Hhi3]].
  unfold GZ_STATE_SIZE in Hhi3.
  pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
  destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                     & pad03 & pad13 & p13 & p23 & Hhead3 & _).
  unfold gz_head in Hhead3.
  pose proof (Lmi _ _ _ _ _ _ _ Henv3) as MI3.
  destruct HRET as [-> | ->]; destruct Hr01 as [Er|Er]; rewrite Er.
  - replace (ret_pc (wz 127628)) with (wz 127628) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
    split; [|exact Hrv1].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hdir3.
  - replace (ret_pc (wz 127628)) with (wz 127628) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    zstep. rewrite sx32_wz by lia.
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (-1 =? -1) with true. cbv iota.
    split; [|unfold in_int; lia].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hdir3.
  - replace (ret_pc (wz 127772)) with (wz 127772) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
    split; [|exact Hrv1].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hdir3.
  - replace (ret_pc (wz 127772)) with (wz 127772) by (apply bv_eq; vm_compute; reflexivity).
    zstep. zstep. first [if_lit | brf Kr].
    zstep. zstep. rewrite sx32_wz by lia.
    apply evt_done. unfold cw_K, cw_at. cbn [fst snd]. change (-1 =? -1) with true. cbv iota.
    split; [|unfold in_int; lia].
    do 22 eexists. split; [reflexivity|].
    split; [split; [reflexivity | rewrite gzw_wz; reflexivity]|]. split; [exact Hfc3|]. split; [exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hdir3.
Qed.

Theorem gzclose_w_ok_d : gzclose_w_d.
Proof using Hstk_close Hstk_dend Hstk_free Hstk_err Hstk_comp Hstk_zero Hstk_nn ERR CLOSE FREE DEND Hcomp Hzero Hzri_frame Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret.
  unfold gzclose_w_d, gz_contract, call_contract. intros f file Hroom Hmw_all Hapi.
  assert (Hdir0 : forall g, f = Some g -> dir1 g)
    by (intros g E; destruct (Hapi g E) as (_ & Hwa & _); exact (proj2 (proj1 (Hwa (Hmw_all g E))))).
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Hwok) Hlo Hsp Hfc.
  unfold gzio_pc_u. cw_laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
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
    assert (Hf1 : gzf' s mm file f);
    [ eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
        [exact Kf | intros g' E; exact (proj1 (Hapi g' E)) | exact MU | exact WM | apply stack_disj_c3; exact Hssep]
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
    destruct Hf1 as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. zstep. first [if_lit | cbr K].
    do 5 zstep.
    ileave. unfold gzclose_w. apply cw_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact (proj1 Hown_e)|]. split; [exact (proj2 Hown_e)|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity] | exact I]|].
    split; [unfold Z_STREAM_ERROR; lia | reflexivity]. }
  (* a handle *)
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof (Hmw_all g eq_refl) as Hmw.
  assert (Hmw' : g_mode g = 31153) by (rewrite Hmw; reflexivity).
  pose proof Hf1 as Hf0. destruct Hf0 as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  clear Hzs Hfields Hmem Hz.
  unfold gz_head in Hhead.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile in Hal.
  zstep. zstep. zstep. cbr K0. zstep. zstep. ubr KA.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. cbr K1.
  assert (Hw0 : cw_wok g g).
  { split; [exact Hapi|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|]. lia. }
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  ileave.
  unfold gzclose_w. replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := cw_J ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g).
  { (* the pending seek: gz_zero *)
    pose proof Kf1 as Hf1c. unfold keep in Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
    pose proof (keep_intro _ Hz1) as Kz1. clear Hfields1 Hmem1 Hz1.
    unfold gz_head in Hhead1.
    unfold implM. apply impl_from_evt.
    pose proof Kfields1 as Hfs1. unfold keep in Hfs1. destruct Hfs1 as (_ & _ & _ & _ & _ & Hfskip & _).
    subst skip1.
    pose proof Hgok as Hgsk. unfold gz_ok in Hgsk.
    destruct Hgsk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & Hseekeq & _).
    zstep. zstep. brf Kk.
    - (* no skip pending *)
      assert (Kk0 : g_skip g = 0) by exact Kk.
      assert (Kk1 : g_seek g = 0) by (rewrite Hseekeq, Kk0; reflexivity).
      clear Kk.
      ileave. unfold gz_seek_pending.
      replace (negb (g_skip g =? 0)) with false by (rewrite Kk0; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold cw_J. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      unfold cw_at. do 22 eexists. split; [reflexivity|].
      split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [unfold keep in Kf1; exact Kf1|]. split; [exact Hw0|]. exact (Hdir0 g eq_refl).
    - (* skip pending: gz_zero(state) *)
      assert (Kk0 : g_skip g <> 0) by (intros E; apply Kk; rewrite E; reflexivity).
      assert (Kk1 : g_seek g <> 0) by (rewrite Hseekeq; apply Z.eqb_neq in Kk0; rewrite Kk0; discriminate).
      clear Kk.
      pose proof Kf1 as Hf2. unfold keep in Hf2.
      zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk0).
      assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
      { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
          by (symmetry; apply Z.eqb_neq; exact Kk1). cbv iota in Hr. lia. }
      destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & Hflat).
      eapply implM_post_evt_c3.
      { pose proof (Hzero g file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
        eapply HZ.
        - lia.
        - exact Hmw.
        - exact Hrm.
        - exact Hfresh.
        - exact Hmsg.
        - exact Hout.
        - exact Hsrc.
        - exact Hroom0.
        - exact Henv1.
        - split; [split; [exact Hf2 | reflexivity] |].
          exact (Hwok g eq_refl Hmw).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc. }
      intros r st' ms' Hpost.
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & _ & _ & _ & _ & _ & _ & Hs03).
      pose proof (proj2 Hfr3') as Hdir3.
      replace (ret_pc (Z_to_bv 64 127604)) with (Z_to_bv 64 127604) by (apply bv_eq; vm_compute; reflexivity).
      destruct (cw_call_step c s s st' m _ m3 sp _ ra s0 s1 Hfr1 Hfr3 FR Esp) as (Hfr4 & FR4).
      assert (Ug : gz_used g = x_pos (g_x g) + g_skip g).
      { unfold gz_used. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Kk1). reflexivity. }
      
      assert (Hw3 : cw_wok g (fst r)).
      { eapply (cw_wok_back g g (fst r)); [| exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3 |
                                             | exact (fun _ H => False_ind _ (H Hs03))].
        - split; [intros g' E; injection E as <-; exact (Hapi g eq_refl)|].
          split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|]. rewrite Ug. lia.
        - rewrite Ug. lia. }
      rewrite gzw_wz in He0. subst e0.
      destruct Hr01 as [Er|Er]; rewrite Er.
      + (* gz_zero done: 0x185ec *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold cw_J. rewrite Er. change (0 =? -1) with false. cbv iota.
        unfold cw_at. do 22 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hdir3.
      + (* gz_zero failed: 0x1e9ec *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold cw_J. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold cw_at. do 22 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hdir3. }
  intros [g1 r1] st1 ms1 HJ1. unfold cw_J in HJ1. cbn [fst snd] in HJ1. cbv beta iota zeta.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := cw_K ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g
                                  (if r1 =? -1 then g_err g1 else Z_OK)).
  { destruct (r1 =? -1) eqn:E1.
    - (* gz_zero's error: s1 = err, then gz_comp *)
      destruct HJ1 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                       F2 & fc2 & m2 & jk2 & -> & Ed8 & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hdir2).
      subst q8.
      pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok2 [Hnz2 Hhi2]].
      unfold GZ_STATE_SIZE in Hhi2.
      pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
      destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                         & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & _).
      unfold gz_head in Hhead2.
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
      unfold implM. apply impl_from_evt.
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep.
      ileave.
      eapply (cw_comp_ok ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g g1 (g_err g1) 0x1f31c);
        [right; reflexivity | unfold in_int; lia | exact Hlo | exact Hsp | exact Hlo0 | exact Hwok | exact Henv2
        | exact Hfr2 | exact FR2 | exact Hf2 | exact Hw2 | exact Hdir2 | exact Hfc2].
    - (* s1 = 0, then gz_comp *)
      destruct HJ1 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                       F2 & fc2 & m2 & jk2 & -> & Ed8 & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hdir2).
      subst q8.
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
      unfold implM. apply impl_from_evt.
      zstep. zstep. zstep. zstep.
      ileave.
      eapply (cw_comp_ok ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g g1 Z_OK 0x1f28c);
        [left; reflexivity | unfold in_int, Z_OK; lia | exact Hlo | exact Hsp | exact Hlo0 | exact Hwok | exact Henv2
        | exact Hfr2 | exact FR2 | exact Hf2 | exact Hw2 | exact Hdir2 | exact Hfc2]. }
  intros [g2 r2] st2 ms2 HK2. unfold cw_K in HK2. cbn [fst snd] in HK2. cbv beta iota zeta.
  destruct HK2 as [HK2 Hrv2].
  destruct HK2 as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                   F2 & fc2 & m2 & jk2 & -> & (Ed8 & Ed9) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hdir2).
  subst q8 q9.
  pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g2 eq_refl) as [Hgok2 [Hnz2 Hhi2]].
  pose proof Hw2 as (Hapi2 & Emd2 & Hmw0 & _ & _).
  destruct (Hapi2 g2 eq_refl) as (_ & Hwa2 & _).
  destruct (Hwa2 (eq_trans Emd2 Hmw0)) as (Hfresh2 & _ & _ & Hmsg2 & _).
  pose proof Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & _ & _ & _ & _ & _ & Hdisj2 & Hrng2).
  rewrite Hfile2 in Hrel2.
  replace (wz file) with (wz (addr (g_self g2))) by (rewrite Hfile2; reflexivity).
  eapply cw_tail_ok with (g := g2) (OE := own (Some g)) (jk := jk2);
    [ exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hrv2 | exact Hgok2 | rewrite <- Hfile2; exact Hnz2
    | rewrite <- Hfile2; exact Hhi2 | exact Hdisj2 | exact Hrng2 | exact Hmsg2
    | split; [exact Henv2| split; [exact Hfr2| exact FR2]] | exact Hrel2 | exact Hfresh2
    | exact Hdir2 | exact Hfc2 ].
Qed.

(** gzclose_w's statement as GzContracts states it. *)
Theorem gzclose_w_ok :
  gzclose_w_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof using Hstk_close Hstk_dend Hstk_free Hstk_err Hstk_comp Hstk_zero Hstk_nn ERR CLOSE FREE DEND Hcomp Hzero Hzri_frame Hzrd_frame Hwr_frame Hlaws client Halign cstack_of gunr_munr gbind_mbind gret_mret. exact gzclose_w_ok_d. Qed.

End CW.
