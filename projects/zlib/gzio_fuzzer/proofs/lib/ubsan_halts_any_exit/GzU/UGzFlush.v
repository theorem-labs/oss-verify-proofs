(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzFlush — on the UBSan image ([usegs]), ported from GzC2W.PGzFlush — gzflush's contract on gzio_fuzzer's image (c2, wrappers)

    gzflush (gzio 0x183e4): NULL, a non-writing handle, a flush outside 0..4 or an error return
    Z_STREAM_ERROR; a pending seek runs gz_zero (its error returns the handle's err); then gz_comp(state,
    flush), whose result is ignored, and the handle's err.  The callees: gz_zero by
    [GzContracts.gz_zero_stmt], gz_comp by [GzContracts.gz_comp_stmt]; the caller's world by
    [GzEnvLaws.env_laws], the write handle's fd kept open across gz_zero by [GzEnvLaws.law_wr_frame]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WStmts C2WErr14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UGzPrintf.
Import ListNotations.
Open Scope Z_scope.

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(** The fields' C ranges survive clearing [seek] when nothing is skipped (1.4: seek is the ghost (skip != 0)). *)
Lemma gz_ok_seek0_c2w : forall {ptr DS IS : Type} (g : gzst ptr DS IS), gz_ok g -> g_skip g = 0 -> gz_ok (set_seek 0 g).
Proof.
  intros ptr DS IS g H Hs. pose proof (gz_ok_seek g H) as E. rewrite Hs in E. cbn in E.
  destruct g; cbn in *. subst. exact H.
Qed.

(** A writing handle with the API invariant is [api_ok] again from what an internal call gives back. *)
Lemma api_of_w : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  (s_ain (g_strm g) <> 0 -> in_off g = 0) -> src_in g -> size_want g -> api_ok (Some g).
Proof.
  intros ptr DS IS g Hm Hfr Hmsg Hout Hsrc Hroom Hflat Hsi Hsw g' E. injection E as <-.
  split; [exact Hsrc|]. split.
  - intros _. split; [exact Hfr|]. split; [exact Hroom|]. split; [exact Hsi|].
    split; [exact Hmsg| split; [exact Hout| split; [exact Hflat | exact Hsw]]].
  - intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

(** A C int argument as the machine sees it. *)
Lemma gzw_unsigned_c2w : forall v, in_int v -> bv_unsigned (gzw v) = if v <? 0 then v + 2 ^ 64 else v.
Proof.
  intros v Hv. unfold in_int in Hv. rewrite gzw_wz, unsigned_lit_wrap.
  destruct (Z.ltb_spec v 0) as [Hn|Hp].
  - symmetry. apply Z.mod_unique with (-1); lia.
  - apply Z.mod_small. lia.
Qed.

(* the Z_STREAM_ERROR returns before the frame, the handle and the world unchanged *)
Local Ltac fl_err2 gret_mret Henv Hfc Lrefl Kf Hapi :=
  rewrite gret_mret; apply implM_ret; apply evt_done;
  unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
  split; [exact Henv|]; split; [apply Lrefl|]; split; [apply keeps_nil|];
  unfold keep in Kf; split; [split; [rewrite gzw_wz; reflexivity | exact Kf]|];
  split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|];
  split; [apply gz_step_same; lia | exact Hapi].

Section F.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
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
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzero : gz_zero_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
Hypothesis Hcomp : gz_comp_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame wr_ok.
Hypothesis Hstk_zero : 32 + stack_of FGz_zero <= stack_of FGzflush.
Hypothesis Hstk_comp : 32 + stack_of FGz_comp <= stack_of FGzflush.
(* the entry gz_error(state, Z_OK, NULL) (0x1ed80), and the
   stream state across it *)
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stack_of FGzflush.
Hypothesis Hzrd_keep : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law usegs addr zri iblocks.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Local Notation gzf' := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** What a wrapper keeps of the entry handle [g0] in a handle [g']: the API invariant, the mode (writing), the
    fd, no more position used, and [x.pos] not lowered. *)
Definition w_ok (g0 g' : G) : Prop :=
  api_ok (Some g') /\ g_mode g' = g_mode g0 /\ g_mode g0 = GZ_WRITE /\ g_fd g' = g_fd g0 /\ gz_used g' <= gz_used g0
  /\ x_pos (g_x g0) <= x_pos (g_x g').

(** gzflush's post, for the entry's registers and world. *)
Definition fl_Q (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) : option G * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => owned dblocks iblocks (fst r))
    (res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g0) 0 file).

(** Inside a 32-byte frame saving ra, s0 and s1 at [pc]: [Rr] what the code point needs of s0, s1, a0, a1
    and a2; s2..s11 as at entry; the handle [g'] at [file], [w_ok] of the entry's [g0]; the world framed
    from the entry's, memory at and above the entry sp unchanged. *)
Definition w2_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St) (ms' : machine_state)
    : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
         (m' : mem) (jk : list byte),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom usegs)
    /\ Rr r8 r9 a0 a1 a2 /\ frm0 fc'
    /\ env c s' m' (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ w_ok g0 g'
    /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x).

(** 0x18484 (zlib 1.4): the epilogue with a0 = [v] (the flush test's Z_STREAM_ERROR exit lands here). *)
Lemma fl_exit_at : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z)) g0 g' v
    s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo -> - 2 ^ 63 <= v < 2 ^ 63 ->
  w2_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1edf0
        (fun _ _ a0 _ _ => a0 = gzw v) g' s' ms' ->
  evt usegs (fl_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (Some g', v) s') ms'.
Proof using Hlaws client.
  intros until ms'. intros Henv Hlo Hlo0 Hv H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & jk & -> & Ha0 & Hfc & Henv' & Hfr & FR & Hf & Hw & Hab).
  subst a0.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  do 5 zstep.
  apply evt_done. unfold fl_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split.
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr|]. split; [apply keeps_nil|].
  destruct Hw as (Hapi & Emd & Hmd & Efd & Hused & Hxp).
  split; [split; [reflexivity | exact Hf]|].
  split; [cbn [snd]; exact Hv|].
  split; [|exact Hapi].
  split; [intros E; discriminate|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Emd | lia].
Qed.

(** 0x18480 (zlib 1.4, a2 the handle): return its err. *)
Lemma fl_exit : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (O0 : list (ptr * Z)) g0 g' s' ms'
    (Rr : word -> word -> word -> word -> word -> Prop),
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 32 -> 0 <= lo ->
  w2_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1edec Rr g' s' ms' ->
  (forall r8 r9 a0 a1 a2, Rr r8 r9 a0 a1 a2 -> a2 = Z_to_bv 64 file) ->
  evt usegs (fl_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 (Some g', g_err g') s') ms'.
Proof using Hlaws client.
  intros until Rr. intros Henv Hlo Hlo0 H HRr.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
                 F' & fc' & m' & jk & -> & HR & Hfc & Henv' & Hfr & FR & Hf & Hw & Hab).
  pose proof (HRr _ _ _ _ _ HR) as Ha2. subst a2.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  zstep. rewrite sx32_wz by lia.
  do 5 zstep.
  apply evt_done. unfold fl_Q, gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split.
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  split; [exact Hfr|]. split; [apply keeps_nil|].
  destruct Hw as (Hapi & Emd & Hmd & Efd & Hused & Hxp).
  split; [split; [rewrite gzw_wz; reflexivity | exact Hf]|].
  split; [cbn [snd]; unfold in_int in *; lia|].
  split; [|exact Hapi].
  split; [intros E; discriminate|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Emd | lia].
Qed.


(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed
    from the entry, the saved registers and the memory at and above the entry sp unchanged. *)
Lemma w2_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W jk (ra s0 s1 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono usegs m m' -> mem_inv usegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof using Hlaws client.
  intros until s1. intros Henv Hfr FR Hab Esp MU Hsub WM MI.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** Back from a callee called at the frame's sp. *)
Lemma w2_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) jk (ra s0 s1 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -32)) [] ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof using Hlaws client env addr ptr.
  intros until s1. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree usegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** What an internal call gives back keeps [w_ok]: the API invariant again, the mode, the fd, the position; the
    pending input still from the start of [in] (gz_write keeps it, gz_comp / gz_zero leave none). *)
Lemma w_ok_back : forall (g0 g g' : G),
  w_ok g0 g -> fresh_ok g' -> msg_ok g' -> out_ok g' -> w_back g g' -> gz_used g' <= gz_used g0 ->
  x_pos (g_x g) <= x_pos (g_x g') ->
  ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm g') <> 0 -> in_off g' = 0) -> w_ok g0 g'.
Proof using.
  intros g0 g g' (Hapi & Emd & Hmw & Efd & Hu & Hx) Hfr Hmsg Hout (Emd' & Efd' & Hsr & Hsi & Hsw) Hu' Hx' Hfb.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa (eq_trans Emd Hmw)) as (_ & Hroom & Hsrc0 & _ & _ & Hflat & Hsz0).
  destruct (Hsr Hsrc Hroom) as [Hsrc' Hroom'].
  split; [apply api_of_w; [rewrite Emd', Emd; exact Hmw | exact Hfr | exact Hmsg | exact Hout | exact Hsrc'
                          | exact Hroom' | exact (Hfb Hflat) | exact (Hsi Hsrc0) | exact (Hsw Hsz0)]|].
  split; [rewrite Emd'; exact Emd|]. split; [exact Hmw|]. split; [rewrite Efd'; exact Efd|]. split; lia.
Qed.

(** After gz_error(state, Z_OK, NULL) (zlib 1.4): at 0x18444, s0 the handle, s1 the flush. *)
Definition fl_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file flush : Z) (g0 : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  w2_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1edb0
    (fun r8 r9 _ _ _ => r8 = Z_to_bv 64 file /\ r9 = gzw flush) g' s' ms'.

(** After the seek check (and gz_zero), zlib 1.4: at 0x18474 (a1 the flush) to call gz_comp, or at 0x18480 (a2 the
    handle) with gz_zero's error. *)
Definition fl_J (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file flush : Z) (g0 : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then w2_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1edec
                        (fun r8 r9 _ _ a2 => r8 = Z_to_bv 64 file /\ r9 = gzw flush /\ a2 = Z_to_bv 64 file)
                        (fst r) s' ms'
  else w2_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x1ede0
         (fun r8 r9 _ a1 _ => r8 = Z_to_bv 64 file /\ r9 = gzw flush /\ a1 = gzw flush) (fst r) s' ms'.

(** From 0x1ed6c (the entry tests passed, frame pushed): gz_error(state, Z_OK, NULL), the flush test, the pending
    seek (gz_zero on skip), gz_comp(state, flush), the handle's err.  [again]'s range is a premise via gz_ok. *)
Lemma fl_main : forall (g : G) (file flush : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (c : Cl) (s : St) (lo : Z) ms',
  in_int flush -> gz_room (Some g) 0 -> api_ok (Some g) -> g_mode g = GZ_WRITE -> not_writing g = false ->
  env c s m (owned dblocks iblocks (Some g)) sp tp lo -> wr_okf wr_ok s (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzflush -> bv_unsigned sp mod 16 = 0 ->
  w2_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x1ed98
        (fun _ _ _ a1 a2 => a1 = gzw flush /\ a2 = Z_to_bv 64 file) g s ms' ->
  implM usegs (gzflush gops gfuel (Some g) flush) s
    (fl_Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g) ms'.
Proof using Hstk_nn Hstk_comp Hstk_zero Hcomp Hzero Hzri_frame Hzrd_frame Hwr_frame Hlaws client Halign gbind_mbind gret_mret ERR Hstk_err Hzrd_keep Hzri_keep.
  intros g file flush ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo ms'
         Hfl Hroom Hapi Hmw Hnw Henv Hwok Hlo Hsp HW.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct HW as (ra' & t0 & t1 & t2 & u8 & u9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
                  F' & fc' & m' & jk & -> & (Ea1 & Ea2) & Hfc & Henv1 & Hfr1 & FR & Hf1 & Hw0 & Hab1).
  subst a1 a2.
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Ok26).
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  pose proof (Hstk_nn FGz_error) as Hsn_e.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  unfold implM. apply impl_from_evt.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hhead1 Hzs1 Hfields1 Hmem1 Hz1.
  (* mv s0,a2; mv a0,a2; mv s1,a1; li a1,0; li a2,0; jal gz_error *)
  do 6 zstep. ileave.
  unfold gzflush. rewrite Hnw. cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with
    (Q1 := fl_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file flush g).
  { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
    unfold keep in Khead1, Kzs1, Kfields1, Kmem1, Kz1.
    pose proof Kmem1 as (_ & _ & _ & Hpath1 & _).
    assert (HA0 : 0 < addr (g_self g)) by lia.
    assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
    rewrite Hfile1 in Kzs1, Kz1.
    destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
    pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                  pad01 pad11 ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi Ok25 (path_in_nomsg dblocks iblocks g)
                  (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok (msg_rng addr dblocks iblocks g Hrng1)) as EC.
    cbv zeta in EC. unfold call_contract in EC.
    pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
    eapply implM_mono.
    { change (Z_to_bv 64 97420) with (Z_to_bv 64 (gzio_pc_u FGz_error)).
      eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc].
      - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpath1) Ok24)|].
        split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
      - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp. }
    intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
    destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
    pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
    replace (ret_pc (Z_to_bv 64 126384)) with (Z_to_bv 64 126384) by (apply bv_eq; vm_compute; reflexivity).
    destruct (w2_call_step c s s st2 m _ m2 sp _ ra s0 s1 Hfr1 Hfr2 FR Hab1 Esp) as (Hfr3 & FR3 & Hab3).
    pose proof (rel_err0_w usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                  _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                  pad01 pad11 p11 p21 Hmw Hsrc Kzs1 Kfields1 Kmem1 Kz1 Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
    rewrite <- Hfile1 in Hrel2.
    assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
    { split; [split; [exact Hfile1 | exact Hrel2] |]. intros g0 E. injection E as <-.
      split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
      unfold GZ_STATE_SIZE. split; lia. }
    assert (Hw1 : w_ok g (set_msg None (set_err err' (set_have have' g)))).
    { split; [exact (api_ok_err0 g have' err' Hmw Hapi)|]. split; [reflexivity|]. split; [exact Hmw|].
      split; [reflexivity|]. split; apply Z.le_refl. }
    unfold fl_E, w2_at. do 22 eexists. split; [reflexivity|].
    split; [split; reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr3|].
    split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hw1| exact Hab3]. }
  intros g1 st1 ms1 HE. unfold fl_E in HE.
  destruct HE as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 &
                  F2 & fc2 & m2 & jk2 & -> & (Eq8 & Eq9) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hab2).
  subst q8 q9.
  unfold implM. apply impl_from_evt.
  (* li a0,-2; li a2,4; bltu a2,s1 (unsigned: a negative flush is out of range too) *)
  zstep. zstep. zstep. brf K2.
  { rewrite (gzw_unsigned_c2w flush Hfl) in K2.
    assert (Hfb : (flush <? 0) || (flush >? Z_FINISH) = true).
    { destruct (Z_lt_le_dec flush 0) as [Hn|Hp].
      - apply orb_true_intro. left. apply Z.ltb_lt. exact Hn.
      - replace (flush <? 0) with false in K2 by (symmetry; apply Z.ltb_ge; exact Hp). cbv iota in K2.
        apply orb_true_intro. right. apply Z.gtb_lt. unfold Z_FINISH. lia. }
    ileave. rewrite Hfb. cbv iota. rewrite gret_mret. apply implM_ret.
    apply (fl_exit_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g1 Z_STREAM_ERROR st1 _
             Henv Hlo32 Hlo0 ltac:(unfold Z_STREAM_ERROR; lia)).
    unfold w2_at. do 22 eexists. split; [reflexivity|].
    split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
    split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
    split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hw2| exact Hab2]. }
  assert (Hf04 : 0 <= flush <= 4).
  { rewrite (gzw_unsigned_c2w flush Hfl) in K2. pose proof Hfl as Hfl'. unfold in_int in Hfl'.
    destruct (Z_lt_le_dec flush 0) as [Hn|Hp].
    - replace (flush <? 0) with true in K2 by (symmetry; apply Z.ltb_lt; exact Hn). cbv iota in K2. lia.
    - replace (flush <? 0) with false in K2 by (symmetry; apply Z.ltb_ge; exact Hp). cbv iota in K2. lia. }
  clear K2.
  ileave.
  replace ((flush <? 0) || (flush >? Z_FINISH)) with false.
  2:{ symmetry. apply orb_false_intro; [apply Z.ltb_ge | rewrite Z.gtb_ltb; apply Z.ltb_ge]; unfold Z_FINISH; lia. }
  cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := fl_J ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file flush g).
  { (* the pending seek: gz_zero when skip <> 0 *)
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok1 _].
    pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    pose proof (keep_intro _ Hfields2) as Kfields2. clear Hzs2 Hmem2 Hz2.
    pose proof Kfields2 as Hfs2. unfold keep in Hfs2. destruct Hfs2 as (_ & _ & _ & _ & _ & Hfskip & _).
    subst skip2. clear Kfields2.
    unfold gz_head in Hhead2.
    pose proof Hw2 as (Hapi1 & Emd1 & _ & Efd1 & Hused1 & Hxp1).
    assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
    unfold implM. apply impl_from_evt.
    (* mv a1,s1; ld a0,112(s0); beqz a0 *)
    zstep. zstep. zstep. brf Kk.
    - (* skip = 0: 0x18474 *)
      ileave. unfold gz_seek_pending.
      replace (negb (g_skip g1 =? 0)) with false by (rewrite Kk; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold fl_J. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      unfold w2_at. do 22 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; reflexivity]|].
      split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
      split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hw2| exact Hab2].
    - (* skip <> 0: gz_zero(state), 1.4's one-argument form *)
      zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g1 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk).
      assert (Kk0 : g_seek g1 <> 0).
      { rewrite (gz_ok_seek _ Hgok1). destruct (Z.eqb_spec (g_skip g1) 0) as [E|E]; [contradiction | discriminate]. }
      assert (Hrm : x_pos (g_x g1) + g_skip g1 <= POS_MAX).
      { pose proof (Hroom g eq_refl) as Hr. unfold gz_used in Hused1.
        replace (g_seek g1 =? 0) with false in Hused1 by (symmetry; apply Z.eqb_neq; exact Kk0).
        cbv iota in Hused1. destruct (g_seek g =? 0); lia. }
      destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
      destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & _ & Hmsg1 & Hout1 & Hflat1).
      pose proof Hgok1 as Hgsk. unfold gz_ok in Hgsk.
      destruct Hgsk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk & _).
      eapply implM_post_evt_c3.
      { pose proof (Hzero g1 file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc_u] in HZ.
        eapply HZ.
        - lia.
        - exact Hmw1.
        - exact Hrm.
        - exact Hfresh1.
        - exact Hmsg1.
        - exact Hout1.
        - exact Hsrc1.
        - exact Hroom1.
        - exact Henv2.
        - split; [split; [exact Hf2 | reflexivity] |].
          rewrite Efd1. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 (Hwok g eq_refl Hmw)).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'. destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & _ & Hxp3 & _ & _ & _
                                  & _ & Hs03).
      replace (ret_pc (Z_to_bv 64 126416)) with (Z_to_bv 64 126416) by (apply bv_eq; vm_compute; reflexivity).
      destruct (w2_call_step c s st1 st' m _ m3 sp _ ra s0 s1 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      assert (Hw3 : w_ok g (fst r)).
      { eapply (w_ok_back g g1 (fst r)); [exact Hw2 | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hwb3 | | lia
                                         | exact (fun _ H => False_ind _ (H Hs03))].
        (* [gz_used (fst r) <= x_pos + skip]
           of its entry g1, which is gz_used g1 by gz_ok's seek law *)
        pose proof (gz_used_ok g1 Hgok1) as Eu1. lia. }
      rewrite gzw_wz in He0. subst e0.
      destruct Hr01 as [Er|Er]; rewrite Er.
      + (* gz_zero done: 0x18474 *)
        do 4 zstep. first [if_lit | brf Kr].
        apply evt_done. unfold fl_J. rewrite Er. change (0 =? -1) with false. cbv iota.
        unfold w2_at. do 22 eexists. split; [reflexivity|].
        split; [split; [reflexivity | split; reflexivity]|].
        split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hab4.
      + (* gz_zero failed: 0x18480 *)
        do 4 zstep. first [if_lit | brf Kr].
        apply evt_done. unfold fl_J. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold w2_at. do 22 eexists. split; [reflexivity|].
        split; [split; [reflexivity | split; reflexivity]|].
        split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hw3|]. exact Hab4. }
  intros [g2 r2] st2 ms2 HJ2. unfold fl_J in HJ2. cbn [fst snd] in HJ2. cbv beta iota.
  destruct (r2 =? -1) eqn:E2.
  { (* gz_zero's error: the handle's err *)
    rewrite gret_mret. apply implM_ret.
    apply (fl_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g2 st2 ms2 _ Henv Hlo32 Hlo0 HJ2).
    intros r8 r9 a0' a1' a2' (_ & _ & E). exact E. }
  (* gz_comp(state, flush) *)
  destruct HJ2 as (ra3 & y0 & y1 & y2 & q8 & q9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 &
                   F3 & fc3 & m3 & jk3 & -> & (Eq8 & Eq9 & Eb1) & Hfc3 & Henv3 & Hfr3 & FR3 & Hf3 & Hw3 & Hab3).
  subst q8 q9 b1.
  pose proof Hw3 as (Hapi3 & Emd3 & _ & Efd3 & Hused3 & _).
  destruct (Hapi3 g2 eq_refl) as (Hsrc3 & Hwa3 & _).
  assert (Hmw3 : g_mode g2 = GZ_WRITE) by (rewrite Emd3; exact Hmw).
  destruct (Hwa3 Hmw3) as (Hfresh3 & Hroom3 & _ & Hmsg3 & Hout3 & Hflat3).
  pose proof Hf3 as Hf3c. destruct Hf3c as [[Hfile3 Hrel3] Hok3]. destruct (Hok3 g2 eq_refl) as [Hgok3 _].
  pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
  assert (Hain3 : s_ain (g_strm g2) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g2) 0) as [Es|Ns]; [destruct (proj1 Hfresh3 Es) as [Ea _]; lia|].
    destruct (Hsrc3 N0) as [off Eoff].
    destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                       & pad03 & pad13 & p13 & p23 & _ & _ & _ & Hmem3 & _).
    destruct Hmem3 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom3 Ns N0). unfold in_off in Hroom3. rewrite Eoff in Hroom3. lia. }
  unfold implM. apply impl_from_evt.
  zstep. zstep. ileave.
  rewrite gbind_mbind.
  eapply implM_bind.
  { pose proof (Hcomp g2 file flush) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc_u] in HC.
    eapply HC.
    - unfold Z_BLOCK. lia.
    - exact Hmw3.
    - exact Hfresh3.
    - exact Hmsg3.
    - exact Hout3.
    - exact Hain3.
    - exact Henv3.
    - split; [split; [exact Hf3 | reflexivity] |]. split; [reflexivity|].
      split; [rewrite Efd3; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr3 (Hwok g eq_refl Hmw))|].
      intros bs off ua Eu Ha. destruct (Hsrc3 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc3. }
  intros [g4 r4] st4 ms4 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F4 & fc4 & m4 & Ems &
                     Hfc4 & Henv4 & Hfr4 & Hkp4 & HR4).
  subst ms4. destruct HR4 as (((He0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr014 & Hsz4 & Hxp4 & Hai4 & _
                              & Hs04).
  cbn [fst snd] in *.
  replace (ret_pc (Z_to_bv 64 126440)) with (Z_to_bv 64 126440) by (apply bv_eq; vm_compute; reflexivity).
  destruct (w2_call_step c s st2 st4 m _ m4 sp _ ra s0 s1 Hfr3 Hfr4 FR3 Hab3 Esp) as (Hfr5 & FR5 & Hab5).
  assert (Hw4 : w_ok g g4).
  { eapply (w_ok_back g g2 g4); [exact Hw3 | exact Hfr4' | exact Hmsg4 | exact Hout4 | exact Hwb4 | lia | lia
                                | exact (fun _ H => False_ind _ (H Hs04))]. }
  cbv beta iota. rewrite gret_mret.
  unfold implM. apply impl_from_evt.
  zstep. ileave. apply implM_ret.
  apply (fl_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file _ g g4 st4 _
           (fun _ _ _ _ a2 => a2 = Z_to_bv 64 file) Henv Hlo32 Hlo0).
  - unfold w2_at. do 22 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Hfc4|]. split; [exact Henv4|]. split; [exact Hfr5|].
    split; [exact FR5|]. split; [exact Hf4|]. split; [exact Hw4|]. exact Hab5.
  - intros r8 r9 a0' a1' a2' E. exact E.
Qed.


Local Ltac fl_pop3 Hfc Lpop c s sp tp lo m Henv Henv1 Esp FR Hfr1 Hf1 Hapi :=
  apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
  split;
  [ eapply (Lpop c s _ _ sp _ tp lo s m _ Henv1 Henv);
    [ rewrite Esp; lia
    | rewrite Esp; pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hs2;
      cbn [cells_size csize Nat.add Z.of_nat] in Hs2; change (Z.of_nat 32) with 32 in Hs2;
      replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia; exact Hs2 ] |];
  split; [exact Hfr1|]; split; [apply keeps_nil|];
  split; [split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]
                 | first [exact Hf1 | exact I]]|];
  split; [cbn [snd]; unfold Z_STREAM_ERROR; lia|];
  split; [apply gz_step_same; lia | first [exact Hapi | (intros g' E; discriminate)]].

Theorem gzflush_ok :
  gzflush_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Proof using Hstk_nn Hstk_comp Hstk_zero Hcomp Hzero Hzri_frame Hzrd_frame Hwr_frame Hlaws client Halign gbind_mbind gret_mret ERR Hstk_err Hzrd_keep Hzri_keep.
  unfold gzflush_stmt, gz_contract, call_contract. intros f file flush Hfl Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Ha1 & Hwok) Hlo Hsp Hfc.
  subst a1. unfold gzio_pc_u.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  pose proof (Hstk_nn FGz_error) as Hsn_e.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (keep_intro _ Hf) as Kf. unfold keep in Kf.
  unfold implM. apply impl_from_evt.
  (* the frame *)
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 4 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Hf1 : gzf' s mm file f) end.
  { eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
      [exact Kf | intros g' E; exact (proj1 (Hapi g' E)) | exact MU | exact WM | apply stack_disj_c3; exact Hssep]. }
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Henv1 : env c s mm (owned dblocks iblocks f) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo Henv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
      by (intros x Hx; apply MU; cbn; split; [lia | exact I])
  end.
  clear MU WM.
  destruct f as [g|].
  2:{ (* NULL: Z_STREAM_ERROR *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. zstep. first [if_lit | br K]. do 5 zstep. ileave.
    unfold gzflush. rewrite gret_mret. apply implM_ret.
    fl_pop3 Hfc Lpop c s sp tp lo m Henv Henv1 Esp FR Hfr1 Hf1 Hapi. }
  (* a handle *)
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & _).
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal. rewrite <- Hfile1 in Hal.
  apply head_again_c4 in Hhead1.
  zstep. zstep. zstep. br K0. zstep. zstep. ubr KA.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: Z_STREAM_ERROR *)
    do 5 zstep. ileave.
    unfold gzflush. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite gret_mret. apply implM_ret. fl_pop3 Hfc Lpop c s sp tp lo m Henv Henv1 Esp FR Hfr1 Hf1 Hapi. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  assert (Hw0 : w_ok g g).
  { split; [exact Hapi|]. split; [reflexivity|]. split; [exact Hmw|]. split; [reflexivity|]. split; lia. }
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - (* no error *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    clear K3.
    ileave.
    apply (fl_main g file flush ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo _ Hfl Hroom Hapi Hmw
             ltac:(unfold not_writing; rewrite Hmw, Hew; reflexivity) Henv Hwok Hlo Hsp).
    unfold w2_at. do 22 eexists. split; [reflexivity|].
    split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|]. split; [exact Hf1|]. split; [exact Hw0|]. exact Hab1.
  - (* an error: again *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + (* not retryable: Z_STREAM_ERROR *)
      do 5 zstep. ileave.
      unfold gzflush. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K3. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      rewrite gret_mret. apply implM_ret. fl_pop3 Hfc Lpop c s sp tp lo m Henv Henv1 Esp FR Hfr1 Hf1 Hapi.
    + (* retryable (EAGAIN) *)
      ileave.
      assert (Hnw : not_writing g = false).
      { unfold not_writing. rewrite Hmw.
        replace (g_err g =? Z_OK) with false
          by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
        replace (g_again g =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
        reflexivity. }
      apply (fl_main g file flush ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo _ Hfl Hroom Hapi Hmw Hnw
               Henv Hwok Hlo Hsp).
      unfold w2_at. do 22 eexists. split; [reflexivity|].
      split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [exact Hf1|]. split; [exact Hw0|]. exact Hab1.
Qed.

End F.
