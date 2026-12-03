(* SPDX-License-Identifier: MIT *)
(** * GzC3.PGzVacate — zlib 1.4's gz_vacate(state) on gzio_fuzzer's image

    gz_vacate (gzio 0x18314, gzwrite.c 1.4 l.393-411), the callee gzvprintf's second vacate makes (its first is
    inlined): if the pending input reaches into the second half of [in] ([next_in != NULL] and
    [next_in + avail_in > in + size]), gz_comp(state, Z_NO_FLUSH), then [next_in = in] when nothing is left
    (else memmove the rest down; the flag: the second half still occupied).  The statement here is the base one
    (no write fails: [GzContracts.gz_comp_stmt2] leaves nothing pending), with input pending at entry, so the
    relation pins [next_in] ([GzRel.gz_fields]) and the memmove arm does not arise; [gz_vacate_stmt]'s post says
    the flag is false.  Its pc and its stack budget [vac_stk] are explicit (gz_vacate is not a [gz_fn]); the
    instance supplies [vac_stk] with gz_comp's budget below it.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3 Require Import GzVFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import PGzPrintf.
Import ListNotations.
Open Scope Z_scope.

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

Definition GZ_VACATE_PC : Z := 0x18418.

Section VA.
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
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Variable vac_stk : Z.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hcomp : gz_comp_stmt2 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame wr_ok.
Hypothesis Hstk_comp : 16 + stack_of FGz_comp <= vac_stk.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_vacate's contract, base: input pending at entry (gzvprintf's second vacate, after [avail_in += len]); no write
    fails, so the flag comes back false. *)
Definition gz_vacate_stmt : Prop :=
  forall (g : G) (file : Z),
  g_mode g = GZ_WRITE -> g_size g <> 0 -> s_ain (g_strm g) <> 0 -> s_ain (g_strm g) < 2 ^ 31 ->
  fresh_ok g -> msg_ok g -> out_ok g -> src_ok g ->
  call_contract psegs env frame GZ_VACATE_PC vac_stk (owned dblocks iblocks (Some g)) (gz_vacate gops gfuel g) [] []
    (fun r => owned dblocks iblocks (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => gzf' s m file (Some g) /\ a0 = Z_to_bv 64 file /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => a0' = Z_to_bv 64 0 /\ snd r = false /\ gzf' s' m' file (Some (fst r))
                        /\ fresh_ok (fst r) /\ msg_ok (fst r) /\ out_ok (fst r) /\ w_back g (fst r)
                        /\ gz_used (fst r) = gz_used g /\ g_size (fst r) = g_size g
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_direct (fst r) = g_direct g
                        /\ ((fst r = g /\ in_off g + s_ain (g_strm g) <= g_size g)
                            \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))).

(** [lwu]'s zero extension of a small word. *)
Lemma zx32_wz_va : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** A write inside what the gz layer owns, inside gz_vacate's 16-byte frame. *)
Lemma va_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W (ra s0 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s0. intros Henv Hfr FR Hab Esp MU Hsub WM MI.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** Back from a callee called at gz_vacate's sp. *)
Lemma va_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) (ra s0 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -16)) [] ->
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s0. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** The epilogue (0x1837c, 0x18390, 0x183a8: ld ra; ld s0; add sp,16; ret), a0 already set. *)
Lemma va_exit : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c s m lo
    (O0 : list (ptr * Z)) (rr : A) (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop) s' pc ms',
  (pc = 0x18480 \/ pc = 0x18494 \/ pc = 0x184ac) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 16 -> 0 <= lo ->
  (exists (ra' t0 t1 t2 r8 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
     ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 r8 s1 a0 a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom psegs)
     /\ frm0 fc' /\ env c s' m' (O' rr) (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo /\ frame c s s' m m' sp []
     /\ rw_cells psegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra] /\ R rr s' m' a0) ->
  evt psegs (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] O' R rr s') ms'.
Proof.
  intros until ms'. intros Hpc Henv Hlo Hlo0 H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m'
                 & -> & Hfc & Henv' & Hfr & FR & HR).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply sp_minus_c3; lia).
  assert (Hpop : env c s' m' (O' rr) sp tp lo).
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells psegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 16) with 16 in Hs2. replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  destruct Hpc as [-> | [-> | ->]]; do 4 zstep;
    (apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|];
     split; [exact Hfc|]; split; [exact Hpop|]; split; [exact Hfr|]; split; [apply keeps_nil| exact HR]).
Qed.

Lemma pin_in0_va : forall (g : G) inp, s_src (g_strm g) = SrcIn 0 -> s_ain (g_strm g) = 0 ->
  g_mode g = GZ_WRITE ->
  (g_size g <> 0 ->
     match s_src (g_strm g) with
     | SrcIn off => (inp = inp + off /\ 0 <= off <= zlen (b_data (g_in g)))
                    \/ (inp = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
     | SrcUser _ _ => True
     end)
  /\ (g_size g = 0 -> s_src (g_strm g) = SrcIn 0 /\ s_ain (g_strm g) = 0).
Proof.
  intros g inp Es Ea _. split.
  - intros _. rewrite Es. left. split; [lia|]. split; [lia|]. unfold zlen. lia.
  - intros _. split; assumption.
Qed.

Theorem gz_vacate_ok : gz_vacate_stmt.
Proof.
  unfold gz_vacate_stmt, call_contract. intros g file Hmw Hsz Ha Ha31 Hfresh Hmsg Hout Hsrc.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hf & Ha0 & Hwok) Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct (proj2 Hf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hsrc Ha) as (off & Eoff).
  pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as KHenv.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB psegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 4 zstep.
  unfold keep in Kf, KHenv.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply sp_minus_c3; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf1 : gzf' s mm file (Some g));
    [ eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
        [exact Kf | intros g' E; injection E as <-; exact Hsrc | exact MU | exact WM | apply stack_disj_c3; exact Hssep]
    | ];
    assert (Henv1 : env c s mm (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -16)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo KHenv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp [])
      by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
      by (intros x Hx; apply MU; cbn; split; [lia | exact I])
  end.
  clear MU WM.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as (Hfi1 & _ & _ & _ & _ & _ & Hfni1 & _).
  destruct (Hfi1 Hsz) as (pin & Epin & Einp).
  specialize (Hfni1 Ha). rewrite Eoff in Hfni1.
  pose proof Hmem1 as (_ & _ & Hus1 & _).
  specialize (Hus1 Ha). rewrite Eoff in Hus1.
  assert (Hlen : zlen (b_data (g_in g)) = 2 * g_size g) by (rewrite (Hinlen Hsz), Hmw; reflexivity).
  assert (Hrin : 0 < addr pin /\ addr pin + zlen (b_data (g_in g)) < 2 ^ 63).
  { rewrite Forall_forall in Hrng1.
    assert (Hin : In (addr pin, addr pin + zlen (b_data (g_in g))) (gz_fp addr dblocks iblocks g)).
    { unfold gz_fp, gz_allocs, gz_owned, fp_of. right. apply in_map_iff. exists (pin, zlen (b_data (g_in g))).
      split; [reflexivity|]. apply in_or_app. left. rewrite (proj2 (Z.eqb_neq _ _) Hsz). apply in_or_app. left.
      unfold buf_allocs. rewrite Epin. left. reflexivity. }
    pose proof (Hrng1 _ Hin) as R. cbn [fst snd] in R. exact R. }
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hfields1 Hmem1 Hz1.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  subst ni1 inp1.
  (* ld a0,136(a0); beqz a0: next_in = in + off, not NULL *)
  zstep. zstep. brf K0.
  { exfalso. lia. }
  (* lwu a1,144(s0); lwu a2,40(s0); ld a3,48(s0); add a0,a0,a1; add a2,a3,a2; bgeu a2,a0 *)
  zstep. zstep. zstep. zstep. zstep. zstep. brf K1;
    rewrite !zx32_wz_va in K1 by lia; rewrite !unsigned_lit_wrap in K1;
    change 18446744073709551615 with (Z.ones 64) in K1; rewrite !Z.land_ones in K1 by lia;
    repeat (rewrite Z.mod_small in K1 by lia).
  - (* the input ends inside the first half: 0x1838c, nothing to do *)
    ileave. unfold gz_vacate.
    replace (in_off g + s_ain (g_strm g) <=? g_size g) with true
      by (symmetry; apply Z.leb_le; unfold in_off; rewrite Eoff; lia).
    rewrite gret_mret. apply implM_ret.
    zstep.
    apply (va_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo _ (g, false) _ _ s 0x18494 _
             ltac:(right; left; reflexivity) Henv Hlo16 Hlo0).
    do 20 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|]. split; [exact FR|].
    cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hf1|].
    split; [exact Hfresh|]. split; [exact Hmsg|]. split; [exact Hout|].
    split; [split; [reflexivity | split; [reflexivity | tauto]]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [reflexivity | unfold in_off; rewrite Eoff; lia].
  - (* the input reaches into the second half: gz_comp(state, Z_NO_FLUSH) *)
    (* mv a0,s0; li a1,0; jal gz_comp *)
    zstep. zstep. zstep. ileave. unfold gz_vacate.
    replace (in_off g + s_ain (g_strm g) <=? g_size g) with false
      by (symmetry; apply Z.leb_gt; unfold in_off; rewrite Eoff; lia).
    rewrite gbind_mbind.
    eapply implM_bind.
    { pose proof (Hcomp g file Z_NO_FLUSH) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc] in HC.
      eapply HC.
      - unfold Z_NO_FLUSH, Z_BLOCK. lia.
      - exact Hmw.
      - exact Hfresh.
      - exact Hmsg.
      - exact Hout.
      - exact Ha31.
      - exact Henv1.
      - split; [split; [exact Hf1 | reflexivity] |].
        split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
        split; [exact Hwok|].
        intros bs off' ua Eu Ha'. rewrite Eoff in Eu. discriminate.
      - rewrite Esp. lia.
      - rewrite Esp. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [g4 r4] st4 ms4 Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F4 & fc4 & m4 & Ems &
                       Hfc4 & Henv4 & Hfr4 & Hkp4 & HR4).
    subst ms4. destruct HR4 as (((He0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr014 & Hsz4 & Hxp4 & Hai4
                                & Hdir4 & Hr04 & Hs04).
    cbn [fst snd] in *.
    replace (ret_pc (Z_to_bv 64 99412)) with (Z_to_bv 64 99412) by (apply bv_eq; vm_compute; reflexivity).
    destruct (va_call_step c s s st4 m m1 m4 sp ra s0 Hfr1 Hfr4 FR Hab1 Esp) as (Hfr5 & FR5 & Hab5).
    cbv beta iota. rewrite Hs04. change (0 =? 0) with true. cbv iota. rewrite gret_mret. apply implM_ret.
    pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
    pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 g4 eq_refl) as [Hgok4 _].
    pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
    destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4 & ao4
                       & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
    pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
    pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR5) as KFR5. pose proof (keep_intro _ Hab5) as KHab5.
    pose proof (keep_intro _ Hfr5) as KHfr5. pose proof (keep_intro _ Henv4) as KHenv4.
    clear Hfields4 Hmem4 Hz4 FR5 Hab5 Hfr5.
    unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
    (* lwu a2,144(s0); ld a3,48(s0); beqz a2: nothing left, 0x183a0 *)
    zstep. zstep. rewrite Hs04, (zx32_wz_va 0) by lia. zstep. first [if_lit | brf Kz].
    (* li a0,0; sd a3,136(s0): next_in = in *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl psegs mm) as WMz end.
    zstep. zstep.
    set (g2 := set_src (SrcIn 0) g4).
    unfold keep in Kfields4, Kmem4, Kz4, KFR5, KHab5, KHfr5, KHenv4.
    assert (Hrel5 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m0 (addr (g_self g4)) g2).
    { eapply (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                m4 m0 g4 g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
        [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
        | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
          intros x Hx; cbn in Hx |- *; split; [lia | exact I]
        | exact WMz
        | rewrite <- Hfile4; unfold gz_head; exact Hhead4
        | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
        | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
          refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
          [ intros C; exfalso; apply C; exact Hs04
          |
            intros Hm; exact (pin_in0_va g2 inp4 eq_refl Hs04 Hm) ]
        | exact Hs04
        | .. ]; reflexivity. }
    assert (Hf5 : gzf' st4 m0 file (Some g2)).
    { split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |].
      intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz | exact Hhi]]. }
    destruct (va_own_step c s st4 m m4 m0 (owned dblocks iblocks (Some g4)) sp tp lo [(file + 136, file + 184)]
                ra s0 KHenv4 KHfr5 KFR5 KHab5 Esp MUz) as (Henv5 & Hfr6 & FR6 & Hab6);
      [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
        rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
      | exact WMz | assumption | ].
    apply (va_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo _ (g2, false) _ _ st4 0x184ac _
             ltac:(right; right; reflexivity) Henv Hlo16 Hlo0).
    do 20 eexists. split; [reflexivity|].
    split; [exact Hfc4|]. split; [exact Henv5|]. split; [exact Hfr6|]. split; [exact FR6|].
    cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hf5|].
    split; [exact Hfr4'|]. split; [exact Hmsg4|]. split; [exact Hout4|].
    split.
    { destruct Hwb4 as (Em4 & Efd4 & _ & _ & Hsw4). split; [exact Em4|]. split; [exact Efd4|].
      split; [intros _ _; split; [intros C; exfalso; exact (C Hs04) | intros _ C; exfalso; exact (C Hs04)]|].
      split; [intros _; exists 0; reflexivity| exact Hsw4]. }
    split; [exact Hused4|]. split; [exact (Hsz4 Hsz)|]. split; [exact Hxp4|]. split; [exact Hdir4|].
    right. split; [exact Hs04 | reflexivity].
Qed.

End VA.
