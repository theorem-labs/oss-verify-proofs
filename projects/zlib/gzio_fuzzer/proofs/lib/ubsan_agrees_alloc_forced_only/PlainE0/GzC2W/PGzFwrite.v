(* SPDX-License-Identifier: MIT *)
(** * GzC2W.PGzFwrite — gzfwrite's contract at zlib 1.4

    gzfwrite (gzio 0x17bbc, gzwrite.c 1.4): NULL, a handle not writing, and a set error that is not a retry ([again]
    = 0) return 0 before any frame; then a 48-byte frame saving ra and s0..s3; gz_error(state, Z_OK, NULL); the
    overflow check (mulhu) never fires for a request below 2^31; an empty request returns 0; otherwise
    gz_write(state, buf, size * nitems) ([GzContracts.gz_write_stmt]) and the number of whole items written (divu).
    gz_error over GzC2W.C2WErr14's kit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC2W Require Import C2WStmts C2WErr14 PGzFlush.
Import ListNotations.
Open Scope Z_scope.

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(** size * nitems as mul and mulhu see it, for a request below 2^31 (the other factor is unbounded only when
    one of them is 0). *)
Lemma mul_land_c2w : forall a b, 0 <= a -> 0 <= b -> a * b < 2 ^ 31 ->
  Z.land a 18446744073709551615 * Z.land b 18446744073709551615 = a * b.
Proof.
  intros a b Ha Hb Hab. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  destruct (Z.eq_dec b 0) as [E|N].
  - subst. rewrite Z.mod_0_l by lia. lia.
  - destruct (Z.eq_dec a 0) as [Ea|Na]; [subst; rewrite Z.mod_0_l by lia; lia|].
    assert (a < 2 ^ 31) by nia. assert (b < 2 ^ 31) by nia.
    rewrite (Z.mod_small a), (Z.mod_small b) by lia. reflexivity.
Qed.

(** divu on two words below 2^64, the divisor not 0. *)
Lemma divu_c2w : forall a b, 0 <= a < 2 ^ 64 -> 0 < b < 2 ^ 64 ->
  mul_div M_DIVU (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a / b).
Proof.
  intros a b Ha Hb.
  change (mul_div M_DIVU (Z_to_bv 64 a) (Z_to_bv 64 b))
    with (if bv_unsigned (Z_to_bv 64 b) =? 0 then Z_to_bv 64 (-1) else bv_divu (Z_to_bv 64 a) (Z_to_bv 64 b)).
  rewrite (unsigned_lit b) by lia. replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (Hq : 0 <= a / b < 2 ^ 64).
  { split; [apply Z.div_pos; lia|]. apply Z.le_lt_trans with a; [apply Z.div_le_upper_bound; nia | lia]. }
  apply bv_eq. rewrite bv_divu_unsigned. rewrite (unsigned_lit a), (unsigned_lit b), (unsigned_lit (a / b)) by lia.
  first [reflexivity | apply bv_wrap_small; change (bv_modulus 64) with (2 ^ 64); lia].
Qed.

(* gzfwrite's returns of 0 before the frame (li a0,0; ret): the handle and the world unchanged *)
Local Ltac fw_ret0_pre gret_mret Henv Hfc Lrefl Kf Hapi :=
  rewrite gret_mret; apply implM_ret; apply evt_done;
  unfold gz_post; do 18 eexists; split; [reflexivity|]; split; [exact Hfc|];
  split; [exact Henv|]; split; [apply Lrefl|]; split; [apply keeps_nil|];
  unfold keep in Kf; split; [split; [rewrite gzw_wz; reflexivity | exact Kf]|];
  split; [cbn [snd]; lia|];
  split; [apply gz_step_same; lia | exact Hapi].

Section FW.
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
Hypothesis Hwrite : gz_write_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis Hstk_err : 48 + stack_of FGz_error <= stack_of FGzfwrite.
Hypothesis Hstk_write : 48 + stack_of FGz_write <= stack_of FGzfwrite.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** Inside gzfwrite's 48-byte frame (ra, s0..s3 saved) at [pc]: [Rr] what the code point needs of s0, s1, s2, s3,
    a0, a1 and a2; s4..s11 as at entry; the handle [g'] at [file] with [w_ok] of the entry's [g0]; the world framed
    from the entry's; memory at and above the entry sp unchanged. *)
Definition fw_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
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

(** After gz_error(state, Z_OK, NULL): at 0x17c18, s0 the handle, s1 the buffer, s2 the size, s3 the count. *)
Definition fw_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Bf size nitems : Z) (g0 : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  fw_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g0 0x17d1c
    (fun r8 r9 r18 r19 _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 Bf /\ r18 = Z_to_bv 64 size
                                /\ r19 = Z_to_bv 64 nitems) g' s' ms'.

(** Back from a callee called at the frame's sp. *)
Lemma fw_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) jk (ra s0 s1 s2 s3 : word),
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

Theorem gzfwrite_ok_if : (forall g : G, gz_ok g -> in_int (g_again g)) ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Proof.
  intros Hag.
  unfold gzfwrite_stmt, gz_contract, call_contract. intros f file Bf size nitems bs Hs Hn Hsn Hlb Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (HBy & HF & Ha0 & Ha1 & Ha2 & Hat & Hwok & HBsp & HB0 & HBhi) Hlo Hsp Hfc.
  subst a0 a1 a2. unfold gzio_pc.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha3]. subst a3.
  pose proof (Hstk_nn FGz_write) as Hsn_w. pose proof (Hstk_nn FGz_error) as Hsn_e.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  pose proof (keep_intro _ HBy) as KBy. pose proof (keep_intro _ Hf) as Kf. clear HBy Hf.
  destruct f as [g|].
  2:{ (* NULL: 0 *)
    unfold keep in Kf. destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    unfold gzfwrite. rewrite gret_mret. apply implM_ret.
    zstep. first [if_lit | br K]. zstep. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]
                   | exact I]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; lia | intros g' E; discriminate]. }
  (* a handle *)
  pose proof Kf as Kf0. unfold keep in Kf0.
  destruct (proj2 Kf0 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof (Hag g Hgok) as Hag0. unfold in_int in Hag0.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Ok26).
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct Kf0 as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  apply head_again_c4 in Hhead.
  unfold implM. apply impl_from_evt.
  zstep. br K0.
  (* mode: lw a4,24(a3); lui a5; addw a5; bne *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: 0 *)
    zstep. zstep. ileave.
    unfold gzfwrite. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    fw_ret0_pre gret_mret Henv Hfc Lrefl Kf Hapi. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* 0x17be0, reached with err 0 or with a retry pending; a4 holds what was tested last: abstract the leaf holding
     the loaded mode, and move pc there *)
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?xF _ ?xfc ?xo ?xm ?xrom) =>
    lazymatch R with
    | context CR [Some (Z_to_bv 64 (g_mode g))] =>
      assert (TAIL : not_writing g = false -> forall a4v : word,
                     ltac:(let R' := context CR [Some a4v] in
                           exact (evt sg Q (MS R' xF (Z_to_bv 64 97508) xfc xo xm xrom))))
    end
  end.
  { intros Hnw a4v.
    (* the frame: add sp,sp,-48; sd ra / s0 / s1 / s2 / s3 *)
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 48%nat Hst.
    apply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
    cbn [mk_CB_cells app] in FR.
    do 6 zstep.
    unfold keep in KBy, Kf.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (Henv1 : env c s mm (owned dblocks iblocks (Some g)) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo);
      [ eapply (Lpush c s m mm _ sp _ tp lo Henv);
        [ rewrite Esp; lia
        | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
        | exact WM | assumption ]
      | ];
      assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
      assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
        by (intros x Hx; apply MU; cbn; split; [lia | exact I]);
      assert (Hf1 : gzf' s mm file (Some g));
      [ eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
          [exact Kf | intros g' E; injection E as <-; exact Hsrc | exact MU | exact WM
          | apply stack_disj_c3; exact Hssep]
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
    pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
    pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
    pose proof (keep_intro _ Hz1) as Kz1. clear Hhead1 Hzs1 Hfields1 Hmem1 Hz1.
    (* mv s1,a0; mv s0,a3; mv a0,a3; mv s2,a1; li a1,0; mv s3,a2; li a2,0; jal gz_error *)
    do 8 zstep. ileave.
    unfold gzfwrite. rewrite Hnw. cbv iota.
    rewrite gbind_mbind.
    eapply implM_bind with
      (Q1 := fw_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Bf size nitems g).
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
      { change (Z_to_bv 64 96308) with (Z_to_bv 64 (gzio_pc FGz_error)).
        eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc].
        - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpath1) Ok24)|].
          split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp. }
      intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
      destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
      pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
      replace (ret_pc (Z_to_bv 64 97564)) with (Z_to_bv 64 97564) by (apply bv_eq; vm_compute; reflexivity).
      destruct (fw_call_step c s s st2 m _ m2 sp _ ra s0 s1 s2 s3 Hfr1 Hfr2 FR Hab1 Esp) as (Hfr3 & FR3 & Hab3).
      pose proof (rel_err0_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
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
      unfold fw_E, fw_at. do 24 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; [reflexivity | split; reflexivity]]|].
      split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr3|].
      split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hw1| exact Hab3]. }
    intros g1 st1 ms1 HE. unfold fw_E, fw_at in HE.
    destruct HE as (ra2 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & w3 & w4 & w5 &
                    w6 & F2 & fc2 & m2 & jk2 & -> & (Eq8 & Eq9 & Eq18 & Eq19) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hw2
                    & Hab2).
    subst q8 q9 q18 q19.
    (* gz_ok's ranges are not needed past gz_error; with them in context, lia and zstep's products took 50-60 s *)
    clear Ok1 Ok2 Ok3 Ok4 Ok5 Ok6 Ok7 Ok8 Ok9 Ok10 Ok11 Ok12 Ok13 Ok14 Ok15 Ok16 Ok17 Ok18 Ok19 Ok20 Ok21 Ok22 Ok23
          Ok24 Ok25.
    try clear Ok26.
    pose proof Hw2 as (Hapi1 & Emd1 & _ & Efd1 & Hu1 & Hx1).
    assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
    destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
    destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
    assert (HBy2 : bytes_at psegs m2 Bf (gz_bytes bs)).
    { eapply bytes_at_agree; [exact KBy|]. intros x Hx. apply Hab2. lia. }
    (* size *)
    assert (Hlen : (nitems * size) mod 2 ^ 64 = size * nitems) by (rewrite Z.mul_comm; apply Z.mod_small; lia).
    assert (Hovf : negb (size =? 0) && negb ((nitems * size) mod 2 ^ 64 / size =? nitems) = false).
    { rewrite Hlen. destruct (Z.eq_dec size 0) as [E|N]; [subst; reflexivity|].
      replace (negb (size =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact N).
      rewrite Z.mul_comm, Z.div_mul by exact N. rewrite Z.eqb_refl. reflexivity. }
    pose proof (mul_land_c2w size nitems Hs Hn Hsn) as Hml.
    cbv zeta. rewrite Hovf, Hlen. cbv iota.
    unfold implM. apply impl_from_evt.
    (* mv a0,s3; mv a1,s2; beqz s2 *)
    zstep. zstep. zstep. brf K3.
    - (* size = 0: the request is empty, 0x17c50 *)
      change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      assert (Hz0 : size * nitems = 0).
      { destruct (Z.eq_dec nitems 0) as [E|N]; [rewrite E; lia|].
        (* nia on the whole context hung (fw2 / fw3t); on these four it is instant *)
        assert (Hsz : size < 2 ^ 64) by (clear - Hs Hn Hsn N; nia).
        rewrite Z.mod_small in K3 by lia. rewrite K3. lia. }
      (* mul a2,a1,a0; beqz a2; li a0,0 *)
      zstep. rewrite Hml, Hz0. zstep. first [if_lit | br K].
      zstep. do 7 zstep. ileave. cbn [andb negb Z.eqb].
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
      split; [eapply Hpop; [exact Henv2 | exact FR2 | reflexivity]|]. split; [exact Hfr2|]. split; [apply keeps_nil|].
      split; [split; [rewrite gzw_wz; reflexivity | exact Hf2]|].
      split; [cbn [snd]; lia|].
      split.
      { split; [intros E; discriminate|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
        split; [exact Emd1|]. split; [exact Efd1|]. split; lia. }
      exact Hapi1.
    - (* mulhu a2,a1,a0; snez a2,a2; beqz a2: no overflow *)
      zstep. zstep. zstep.
      assert (Hmh : (Z.land size 18446744073709551615 * Z.land nitems 18446744073709551615) ≫ 64 = 0).
      { rewrite Hml, Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
      rewrite Hmh. first [if_lit | br K4].
      (* mul a2,a1,a0; beqz a2 *)
      zstep. rewrite Hml. zstep. brf K5.
      + (* nitems = 0: 0 *)
        assert (Hz0 : size * nitems = 0) by (clear - K5 Hs Hn Hsn; first [lia | kclean K5; lia]).
        zstep. do 7 zstep. ileave. rewrite Hz0. cbn [andb negb Z.eqb].
        rewrite gret_mret. apply implM_ret. apply evt_done.
        unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
        split; [eapply Hpop; [exact Henv2 | exact FR2 | reflexivity]|]. split; [exact Hfr2|].
        split; [apply keeps_nil|].
        split; [split; [rewrite gzw_wz; reflexivity | exact Hf2]|].
        split; [cbn [snd]; lia|].
        split.
        { split; [intros E; discriminate|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
          split; [exact Emd1|]. split; [exact Efd1|]. split; lia. }
        exact Hapi1.
      + (* gz_write(state, buf, len): mv a0,s0; mv s0,a1; mv a1,s1; jal gz_write *)
        assert (Hnz0 : size * nitems <> 0) by (clear - K5 Hs Hn Hsn; first [lia | kclean K5; lia]).
        clear K3 K5.
        replace (size * nitems =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz0).
        cbv iota.
        do 4 zstep. ileave.
        rewrite gbind_mbind. eapply implM_bind.
        { pose proof (Hwrite g1 file Bf (size * nitems) bs) as HW. unfold gz_contract, call_contract in HW.
          cbn [gzio_pc] in HW.
          eapply HW.
          - lia.
          - exact Hlb.
          - exact HF.
          - exact Hmw1.
          - intros g' E. injection E as <-. pose proof (Hroom g eq_refl) as Hr. unfold gz_used in Hu1. lia.
          - exact Hfresh1.
          - exact Hmsg1.
          - exact Hout1.
          - exact Hsrc1.
          - exact Hroom1.
          - exact Henv2.
          - split; [split; [exact Hf2 | reflexivity] |]. split; [exact HBy2|]. split; [reflexivity|].
            split; [reflexivity|]. split; [rewrite Esp; lia|].
            split; [rewrite Efd1; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 (Hwok g eq_refl Hmw))|].
            split; [exact HB0 | lia].
          - rewrite Esp. lia.
          - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact Hfc2. }
        intros [g2 r2] st3 ms3 Hpost.
        destruct Hpost as (x0 & x1 & x2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & x3 & x4 & x5 & x6 & F3 & fc3 & m3 &
                           Ems & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
        subst ms3. destruct HR3 as (((He0 & Hf3) & Hfr3' & Hmsg3 & Hout3) & Hwb3 & Hused3 & Hr01 & Hdir3 & Hxp3 & Hfl3).
        cbn [fst snd] in *.
        replace (ret_pc (Z_to_bv 64 97644)) with (Z_to_bv 64 97644) by (apply bv_eq; vm_compute; reflexivity).
        rewrite gzw_wz in He0. subst z0.
        destruct (fw_call_step c s st1 st3 m m2 m3 sp _ ra s0 s1 s2 s3 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
        assert (Hs1 : 0 < size < 2 ^ 31).
        { clear - Hnz0 Hs Hn Hsn.
          assert (size <> 0) by (intros E; apply Hnz0; rewrite E; lia).
          assert (nitems <> 0) by (intros E; apply Hnz0; rewrite E; lia).
          assert (size * 1 <= size * nitems) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
        assert (Hr2 : 0 <= r2 <= size * nitems) by (destruct Hr01 as [E|E]; rewrite E; lia).
        unfold implM. apply impl_from_evt.
        (* divu a0,a0,s0; j; ld ra / s0 / s1 / s2 / s3; add sp,sp,48; ret *)
        zstep. rewrite divu_c2w by lia.
        zstep. do 7 zstep. ileave. cbv beta iota. rewrite gret_mret. apply implM_ret. apply evt_done.
        unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc3|].
        split; [eapply Hpop; [exact Henv3 | exact FR4 | reflexivity]|]. split; [exact Hfr4|].
        split; [apply keeps_nil|].
        destruct Hwb3 as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3). destruct (Hsr3 Hsrc1 Hroom1) as [Hsrc3 Hroom3].
        split; [split; [rewrite gzw_wz; reflexivity | exact Hf3]|].
        assert (Hq1 : 0 <= r2 / size) by (apply Z.div_pos; lia).
        assert (Hq2 : r2 / size <= r2).
        { apply Z.div_le_upper_bound; [lia|]. assert (r2 * 1 <= r2 * size) by (apply Z.mul_le_mono_nonneg_l; lia).
          lia. }
        split; [cbn [snd]; lia|].
        split.
        { split; [intros E; discriminate|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
          split; [rewrite Emd3, Emd1; reflexivity|]. split; [rewrite Efd3, Efd1; reflexivity|]. split; lia. }
        apply api_of_w; [rewrite Emd3; exact Hmw1 | exact Hfr3' | exact Hmsg3 | exact Hout3 | exact Hsrc3
                        | exact Hroom3 | exact (Hfl3 Hflat1) | exact (Hsi3 Hsi1) | exact (Hsw3 Hsw1)]. }
  (* err: lw a4,120(a3); beqz a4 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K2.
  - (* no error: 0x17be0 *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K2. rewrite Z.land_ones in K2 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K2); lia. }
    apply TAIL. unfold not_writing. rewrite Hmw, Hew. reflexivity.
  - (* an error: again, lw a4,76(a3); beqz a4 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + (* not a retry: 0 *)
      zstep. zstep. ileave.
      unfold gzfwrite. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K2. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      fw_ret0_pre gret_mret Henv Hfc Lrefl Kf Hapi.
    + (* a retry pending: 0x17be0 *)
      apply TAIL. unfold not_writing. rewrite Hmw.
      replace (g_err g =? Z_OK) with false
        by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K2; rewrite E; reflexivity).
      replace (g_again g =? 0) with false
        by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
      reflexivity.
Qed.

(** gzfwrite's statement at zlib 1.4 over the zlib 1.4 gz model: the [again] premise is gz_ok's 26th conjunct (r59 gzok26). *)
Theorem gzfwrite_ok :
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok.
Proof.
  apply gzfwrite_ok_if. intros g H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & H). exact H.
Qed.

End FW.
