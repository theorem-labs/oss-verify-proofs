(* SPDX-License-Identifier: MIT *)
(** * GzC2W.PGzPuts — gzputs's contract at zlib 1.4

    gzputs (gzio 0x17efc, gzwrite.c 1.4), in a 48-byte frame saving ra and s0..s3, with s3 = -1 first: NULL, a handle
    not writing, and a set error that is not a retry ([again] = 0) return -1; then gz_error(state, Z_OK, NULL)
    (1.4: every write API call clears the error first); strlen(s) (below 2^31 by the statement, so the length check
    never fires); gz_write(state, s, len); and the result [len && put == 0 ? -1 : put] (snez / seqz / and / neg /
    or).  The callees by their statements ([GzContracts.gz_error_stmt2], [GzLibP.strlen_cspec],
    [GzContracts.gz_write_stmt]), the caller's world by [GzEnvLaws.env_laws]; gz_error over GzC2W.C2WErr14's kit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzKeep GzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC2W Require Import C2WStmts C2WErr14 PGzFlush.
Import ListNotations.
Open Scope Z_scope.

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(** A pure callee ([mret] of its result): its contract is a run to its post. *)
Lemma implM_mret_evt_c2w : forall {St A} (a : A) (s : St) (Q : A -> St -> machine_state -> Prop) ms,
  implM psegs (mret a) s Q ms -> evt psegs (Q a s) ms.
Proof. intros St A a s Q ms H. unfold implM, mret in H. exact H. Qed.

Lemma swrap32_small_c2w : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** sext.w of a C int's word. *)
Lemma sextw_c2w : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (Z.land v 18446744073709551615 + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  transitivity (bv_swrap 32 v); [| apply swrap32_small_c2w; exact Hv].
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  f_equal. rewrite (Zplus_mod (v mod 2 ^ 64)), (Zplus_mod v). f_equal. f_equal.
  rewrite (Z.mod_eq v (2 ^ 64)) by lia.
  replace (v - 2 ^ 64 * (v / 2 ^ 64)) with (v + (- (2 ^ 32 * (v / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma lor_ones64_c2w : forall x, 0 <= x < 2 ^ 64 -> Z.lor (Z.ones 64) x = Z.ones 64.
Proof.
  intros x Hx. apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec.
  destruct (Z_lt_le_dec n 64) as [Hl|Hh].
  - rewrite Z.ones_spec_low by lia. reflexivity.
  - rewrite Z.ones_spec_high by lia. cbn [orb].
    destruct (Z.eq_dec x 0) as [E|N]; [subst; apply Z.testbit_0_l|].
    apply Z.bits_above_log2; [lia|]. apply (proj1 (Z.log2_lt_pow2 x n ltac:(lia))).
    apply Z.lt_le_trans with (2 ^ 64); [lia | apply Z.pow_le_mono_r; lia].
Qed.

(** zlib 1.4's result [len && put == 0 ? -1 : (int)put] as snez / seqz / and / neg / or leave it, for a put of 0 or
    len (the plain gz_write). *)
Lemma puts_ret14_c2w : forall r len, 0 <= len < 2 ^ 31 -> (r = 0 \/ r = len) ->
  Z_to_bv 64 (Z.lor (Z.land (0 - Z.land (Z.b2z (0 <? len)) (Z.b2z (r <? 1))) 18446744073709551615) r)
  = Z_to_bv 64 (if negb (len =? 0) && (r =? 0) then -1 else r).
Proof.
  intros r len Hl Hr. apply bv_eq. rewrite !unsigned_lit_wrap.
  destruct (Z.eqb_spec len 0) as [E0|E0].
  - subst len. destruct Hr as [-> | ->]; vm_compute; reflexivity.
  - replace (0 <? len) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
    destruct Hr as [-> | ->].
    + vm_compute. reflexivity.
    + replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
      change (Z.land (Z.b2z true) (Z.b2z false)) with 0. change (0 - 0) with 0.
      rewrite Z.land_0_l, Z.lor_0_l. reflexivity.
Qed.

Section PS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzrd_keep : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law psegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis ERR : gz_error_stmt2 psegs gops gzio_pc stack_of addr env frame.
Hypothesis Hstrlen : strlen_cspec cstack_of addr env frame.
Hypothesis Hwrite : gz_write_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis Hstk_err : 48 + stack_of FGz_error <= stack_of FGzputs.
Hypothesis Hstk_strlen : 48 + cstack_of CStrlen <= stack_of FGzputs.
Hypothesis Hstk_write : 48 + stack_of FGz_write <= stack_of FGzputs.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hcstk_nn : forall f, 0 <= cstack_of f.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** Inside gzputs's 48-byte frame (ra, s0..s3 saved) at [pc]: [Rr] what the code point needs of s0, s1, s2, s3, a0,
    a1 and a2; s4..s11 as at entry; the handle [g'] at [file] with [w_ok] of the entry's [g0]; the world framed from
    the entry's; memory at and above the entry sp unchanged. *)
Definition ps_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (g0 : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St)
    (ms' : machine_state) : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
         (m' : mem) (jk : list byte),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  r18 r19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom psegs)
    /\ Rr r8 r9 r18 r19 a0 a1 a2 /\ frm0 fc'
    /\ env c s' m' (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ w_ok g0 g'
    /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x).

(** After gz_error(state, Z_OK, NULL): at 0x17f50, s0 the handle, s1 the string. *)
Definition ps_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file P : Z) (g0 : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  ps_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x18054
    (fun r8 r9 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 P) g' s' ms'.

(** Back from a callee called at the frame's sp. *)
Lemma ps_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) jk (ra s0 s1 s2 s3 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -48)) [] ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s3. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

Theorem gzputs_ok_if : (forall g : G, gz_ok g -> in_int (g_again g)) ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Proof.
  intros Hag.
  unfold gzputs_stmt, gz_contract, call_contract. intros f file P str Hlen Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Hstr & Ha1 & HPsp & Hwok & Hsl & HP0 & HPhi) Hlo Hsp Hfc.
  subst a1. unfold gzio_pc.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_write) as Hsn_w. pose proof (Hcstk_nn CStrlen) as Hsn_s.
  pose proof (Hstk_nn FGz_error) as Hsn_e.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  pose proof (keep_intro _ Hstr) as KStr. pose proof (keep_intro _ Hf) as Kf. pose proof (keep_intro _ Hsl) as KSl.
  clear Hstr Hf Hsl.
  (* the frame: add sp,sp,-48; sd ra / s0 / s1 / s2 / s3; li s3,-1 *)
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 7 zstep.
  unfold keep in KStr, Kf, KSl.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Henv1 : env c s mm (owned dblocks iblocks f) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo Henv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
      by (intros x Hx; apply MU; cbn; split; [lia | exact I]);
    assert (Hf1 : gzf' s mm file f);
    [ eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
        [exact Kf | intros g' E; exact (proj1 (Hapi g' E)) | exact MU | exact WM | apply stack_disj_c3; exact Hssep]
    | ]
  end.
  clear MU WM.
  assert (Hpop : forall s' (m' : mem) O cs,
            env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo -> rw_cells psegs m' (bv_unsigned sp + -48) cs ->
            cells_size cs = 48%nat -> env c s' m' O sp tp lo).
  { intros s' m' O cs He FR' Hcs. eapply (Lpop _ _ _ _ _ _ _ _ _ _ _ He Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells psegs _ _ _ FR') as Hs2. rewrite Hcs in Hs2.
      change (Z.of_nat 48) with 48 in Hs2. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf1 as [Hfile _]. cbn in Hfile. subst file.
    zstep. first [if_lit | br K].
    do 8 zstep. ileave.
    unfold gzputs. rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [eapply Hpop; [exact Henv1 | exact FR | reflexivity]|].
    split; [exact Hfr1|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity | exact I]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; unfold zlen; lia | intros g' E; discriminate]. }
  (* a handle *)
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof (Hag g Hgok) as Hag0. unfold in_int in Hag0.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Ok26).
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (keep_intro _ Hhead) as Khead. pose proof (keep_intro _ Hzs) as Kzs.
  pose proof (keep_intro _ Hfields) as Kfields. pose proof (keep_intro _ Hmem) as Kmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hzs Hfields Hmem Hz.
  apply head_again_c4 in Hhead.
  zstep. br K0.
  (* mode: lw a2,24(a0); lui; addw; bne *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: -1 *)
    do 8 zstep. ileave.
    unfold gzputs. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [eapply Hpop; [exact Henv1 | exact FR | reflexivity]|]. split; [exact Hfr1|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity | exact Hf1]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; unfold zlen; lia | exact Hapi]. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* 0x17f3c, reached with err 0 or with a retry pending; a2 holds what was tested last *)
  (* the register file is a tree: a2 is the one leaf holding the loaded mode; abstract it, and move pc to 0x17f3c *)
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?xF _ ?xfc ?xo ?xm ?xrom) =>
    lazymatch R with
    | context CR [Some (Z_to_bv 64 (g_mode g))] =>
      assert (TAIL : not_writing g = false -> forall a2v : word,
                     ltac:(let R' := context CR [Some a2v] in
                           exact (evt sg Q (MS R' xF (Z_to_bv 64 98368) xfc xo xm xrom))))
    end
  end.
  { intros Hnw a2v.
    (* mv s0,a0; mv s1,a1; li a1,0; li a2,0; jal gz_error *)
    do 5 zstep. ileave.
    unfold gzputs. rewrite Hnw. cbv iota.
    rewrite gbind_mbind.
    eapply implM_bind with
      (Q1 := ps_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file P g).
    { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
      unfold keep in Khead, Kzs, Kfields, Kmem, Kz.
      pose proof Kmem as (_ & _ & _ & Hpath1 & _).
      assert (HA0 : 0 < addr (g_self g)) by lia.
      assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
      rewrite Hfile in Kzs, Kz.
      destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
      pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt inp outp start skip how eof past rst
                    pad0 pad1 ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi Ok25 (path_in_nomsg dblocks iblocks g)
                    (nomsg_apart addr dblocks iblocks g Hdisj) Hmsgok (msg_rng addr dblocks iblocks g Hrng)) as EC.
      cbv zeta in EC. unfold call_contract in EC.
      pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
      eapply implM_mono.
      { change (Z_to_bv 64 96308) with (Z_to_bv 64 (gzio_pc FGz_error)).
        eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc].
        - cbv beta iota. split; [rewrite <- Hfile; exact Khead|]. split; [exact (conj (proj1 Hpath1) Ok24)|].
          split; [rewrite <- Hfile; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp. }
      intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
      destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
      pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
      replace (ret_pc (Z_to_bv 64 98388)) with (Z_to_bv 64 98388) by (apply bv_eq; vm_compute; reflexivity).
      destruct (ps_call_step c s s st2 m _ m2 sp _ ra s0 s1 s2 s3 Hfr1 Hfr2 FR Hab1 Esp) as (Hfr3 & FR3 & Hab3).
      pose proof (rel_err0_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                    _ m2 g have' err' nxt inp outp start skip ni no ti to how eof past rst ao
                    pad0 pad1 p1 p2 Hmw Hsrc Kzs Kfields Kmem Kz Hdisj Hrng Hk2 GH2) as Hrel2.
      rewrite <- Hfile in Hrel2.
      assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
      { split; [split; [exact Hfile | exact Hrel2] |]. intros g0 E. injection E as <-.
        split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
        unfold GZ_STATE_SIZE. split; lia. }
      assert (Hw1 : w_ok g (set_msg None (set_err err' (set_have have' g)))).
      { split; [exact (api_ok_err0 g have' err' Hmw Hapi)|]. split; [reflexivity|]. split; [exact Hmw|].
        split; [reflexivity|]. split; apply Z.le_refl. }
      unfold ps_E, ps_at. do 24 eexists. split; [reflexivity|].
      split; [split; reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr3|].
      split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hw1| exact Hab3]. }
    intros g1 st1 ms1 HE. unfold ps_E, ps_at in HE.
    destruct HE as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & w3 & w4 & w5 &
                    w6 & F2 & fc2 & m2 & jk2 & -> & (Eq8 & Eq9) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2 & Hab2).
    subst q8 q9.
    pose proof Hw2 as (Hapi1 & Emd1 & _ & Efd1 & Hu1 & Hx1).
    assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
    destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
    destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
    assert (Hstr2 : cstr psegs m2 P str).
    { destruct KStr as [HB HF]. split; [|exact HF]. eapply bytes_at_agree; [exact HB|].
      intros x Hx. apply Hab2. lia. }
    assert (Hsl2 : str_slack m2 P str).
    { destruct KSl as (sl & HB & H8). exists sl. split; [| exact H8].
      eapply bytes_at_agree; [exact HB|]. intros x Hx. apply Hab2. unfold zlen in *. lia. }
    (* mv s2,s1; mv a0,s1; jal strlen *)
    unfold implM. apply impl_from_evt.
    do 3 zstep. ileave.
    cbv zeta.
    replace (zlen str >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
    eapply implM_evt.
    { eapply implM_mret_evt_c2w.
      pose proof (Hstrlen (owned dblocks iblocks (Some g1)) P str) as HS. unfold call_contract in HS.
      eapply HS.
      - exact Henv2.
      - split; [exact Hstr2|]. split; [right; right; rewrite Esp; lia|]. split; [exact Hsl2 | reflexivity].
      - rewrite Esp. lia.
      - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc2. }
    intros ms' Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                       Hfc3 & Henv3 & Hfr3 & Hkp3 & He0).
    subst ms' e0.
    replace (ret_pc (Z_to_bv 64 98400)) with (Z_to_bv 64 98400) by (apply bv_eq; vm_compute; reflexivity).
    destruct (ps_call_step c s st1 st1 m m2 m3 sp _ ra s0 s1 s2 s3 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR3 & Hab3).
    assert (Hstr3 : cstr psegs m3 P str).
    { destruct KStr as [HB HF]. split; [|exact HF]. eapply bytes_at_agree; [exact HB|].
      intros x Hx. apply Hab3. lia. }
    assert (Hf3 : gzf' st1 m3 file (Some g1)).
    { eapply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep);
        [exact Hf2 | exact Hsrc1 | exact Hkp3]. }
    unfold implM. apply impl_from_evt.
    (* mv s1,a0; srl a0,a0,31; bnez a0 *)
    zstep. zstep. zstep.
    assert (Hsh : Z.land (zlen str) 18446744073709551615 ≫ 31 = 0).
    { change 18446744073709551615 with (Z.ones 64). assert (0 <= zlen str) by (unfold zlen; lia).
      rewrite Z.land_ones, Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
    rewrite Hsh. first [if_lit | br K3].
    (* gz_write(state, s, len): mv a0,s0; mv a1,s2; mv a2,s1; jal gz_write *)
    do 4 zstep. ileave.
    rewrite gbind_mbind. eapply implM_bind.
    { pose proof (Hwrite g1 file P (zlen str) str) as HW. unfold gz_contract, call_contract in HW.
      cbn [gzio_pc] in HW.
      eapply HW.
      - unfold zlen in *. lia.
      - reflexivity.
      - destruct Hstr3 as [_ HF]. eapply Forall_impl; [|exact HF]. intros x Hx. cbv beta in *. lia.
      - exact Hmw1.
      - intros g' E. injection E as <-. pose proof (Hroom g eq_refl) as Hr. unfold gz_used in Hu1. lia.
      - exact Hfresh1.
      - exact Hmsg1.
      - exact Hout1.
      - exact Hsrc1.
      - exact Hroom1.
      - exact Henv3.
      - split; [split; [exact Hf3 | reflexivity] |].
        split; [destruct Hstr3 as [HB _]; unfold gz_bytes in HB; rewrite map_app in HB; apply bytes_at_app in HB;
                exact (proj1 HB)|].
        split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Esp; lia|].
        split; [rewrite Efd1; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr4 (Hwok g eq_refl Hmw))|].
        split; [exact HP0 | exact HPhi].
      - rewrite Esp. lia.
      - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc3. }
    intros [g2 r2] st2 ms2 Hpost.
    destruct Hpost as (x0 & x1 & x2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & x3 & x4 & x5 & x6 & F4 & fc4 & m4 & Ems &
                       Hfc4 & Henv4 & Hfr5 & Hkp4 & HR4).
    subst ms2. destruct HR4 as (((Hd0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr01 & Hdir4 & Hxp4 & Hfl4).
    cbn [fst snd] in *.
    replace (ret_pc (Z_to_bv 64 98428)) with (Z_to_bv 64 98428) by (apply bv_eq; vm_compute; reflexivity).
    rewrite gzw_wz in Hd0. subst z0.
    assert (Hlz : 0 <= zlen str < 2 ^ 31) by (unfold zlen in *; lia).
    destruct (ps_call_step c s st1 st2 m m3 m4 sp _ ra s0 s1 s2 s3 Hfr4 Hfr5 FR3 Hab3 Esp) as (Hfr6 & FR4 & Hab4).
    unfold implM. apply impl_from_evt.
    (* snez a1,s1; seqz a2,a0; and; neg; or s3,a1,a0; j *)
    do 6 zstep.
    rewrite (puts_ret14_c2w r2 (zlen str) Hlz Hr01).
    set (v := if negb (zlen str =? 0) && (r2 =? 0) then -1 else r2).
    assert (Hv : - 2 ^ 31 <= v < 2 ^ 31)
      by (unfold v; destruct (negb (zlen str =? 0) && (r2 =? 0)); destruct Hr01 as [E|E]; lia).
    (* sext.w a0,s3 *)
    zstep.
    lazymatch goal with |- context [bv_swrap 32 ?e] =>
      replace (bv_swrap 32 e) with v by (symmetry; apply (sextw_c2w v Hv)) end.
    (* ld ra / s0 / s1 / s2 / s3; add sp,sp,48; ret *)
    do 7 zstep. ileave. cbv beta iota. rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc4|].
    split; [eapply Hpop; [exact Henv4 | exact FR4 | reflexivity]|]. split; [exact Hfr6|]. split; [apply keeps_nil|].
    destruct Hwb4 as (Emd4 & Efd4 & Hsr4 & Hsi4 & Hsw4). destruct (Hsr4 Hsrc1 Hroom1) as [Hsrc4 Hroom4].
    split; [split; [rewrite gzw_wz; reflexivity | exact Hf4]|].
    split; [cbn [snd]; lia|].
    split.
    { split; [intros E; discriminate|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Emd4, Emd1; reflexivity|]. split; [rewrite Efd4, Efd1; reflexivity|].
      split; lia. }
    apply api_of_w; [rewrite Emd4; exact Hmw1 | exact Hfr4' | exact Hmsg4 | exact Hout4 | exact Hsrc4 | exact Hroom4
                    | exact (Hfl4 Hflat1) | exact (Hsi4 Hsi1) | exact (Hsw4 Hsw1)]. }
  (* err: lw a2,120(a0); beqz a2 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K2.
  - (* no error: 0x17f3c *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K2. rewrite Z.land_ones in K2 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K2); lia. }
    apply TAIL. unfold not_writing. rewrite Hmw, Hew. reflexivity.
  - (* an error: again, lw a2,76(a0); beqz a2 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + (* not a retry: -1 *)
      do 8 zstep. ileave.
      unfold gzputs. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K2. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
      split; [eapply Hpop; [exact Henv1 | exact FR | reflexivity]|]. split; [exact Hfr1|]. split; [apply keeps_nil|].
      split; [split; [rewrite gzw_wz; reflexivity | exact Hf1]|].
      split; [cbn [snd]; lia|].
      split; [apply gz_step_same; unfold zlen; lia | exact Hapi].
    + (* a retry pending: 0x17f3c *)
      apply TAIL. unfold not_writing. rewrite Hmw.
      replace (g_err g =? Z_OK) with false
        by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K2; rewrite E; reflexivity).
      replace (g_again g =? 0) with false
        by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
      reflexivity.
Qed.

(** gzputs's statement at zlib 1.4 over the zlib 1.4 gz model: the [again] premise is gz_ok's 26th conjunct (r59 gzok26). *)
Theorem gzputs_ok :
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Proof.
  apply gzputs_ok_if. intros g H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & H). exact H.
Qed.

End PS.
