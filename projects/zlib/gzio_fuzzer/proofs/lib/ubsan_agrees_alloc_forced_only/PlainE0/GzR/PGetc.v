(* SPDX-License-Identifier: MIT *)
(** * GzR.PGetc — gzgetc and gzgetc_ (zlib 1.4 gzread.c) on gzio_fuzzer's plain image: their contracts

    [gzgetc_ok] and [gzgetc__ok] prove [GzReadContracts.gzgetc_stmt] / [gzgetc__stmt] (the same code at two
    addresses) over GzR/RApi.v's 1.4 segments: NULL gives -1 at once; 1.4's entry test refuses a handle not
    reading, or one with a serious error, no stall and nothing buffered (-1, before any frame); past it the frame is
    pushed ([ggc_togo]), then a byte pending in out (pushed back by gzungetc) is returned at once ([ggc_fast]), or
    gz_read(state, cell, 1) runs on a cell of gzgetc's own frame, by [gz_read0_stmt] (GzR/PRead.v gz_read0_ok): on
    the empty file nothing is read, and gzgetc returns -1.  A read handle has no stall (gz_er's slot 16, (R)), so the
    stall clear never runs. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RLook RFetch RRead RApi PAvail PFetch
  PRead PApi GlkAny14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A one-byte array cell is a byte cell. *)
Lemma pg_cb1 : forall m a b, rw_cells psegs m a [CB 1 [b]] -> rw_cells psegs m a [C1 b].
Proof. intros m a b [[_ Hb] Hw]. split; [split; [exact (conj I I)| exact Hb]| exact Hw]. Qed.

(** The bytes of a list from [k] on. *)
Lemma pg_skipn_cons : forall (l : list Z) k, (k < length l)%nat ->
  skipn k (gz_bytes l) = Z_to_bv 8 (nth k l 0) :: skipn (S k) (gz_bytes l).
Proof.
  unfold gz_bytes. induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [map skipn nth]. apply IH. lia.
Qed.

(** Every element of a list of bytes is a byte (and so is the default). *)
Lemma pg_nth_byte : forall (l : list Z) k, Forall (fun c => 0 <= c < 256) l -> 0 <= nth k l 0 < 256.
Proof.
  induction l as [|x l IH]; intros k H; [destruct k; cbn; lia|].
  inversion H as [|? ? Hx Hl]; subst. destruct k as [|k]; [exact Hx| exact (IH k Hl)].
Qed.

Section Getc.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs0 : 0 <= stack_of FGz_read.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis READ0C :
  gz_read0_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pg_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pg_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(** The frame push (in the stack) and the head writes (in what the handle owns) as writes the env law takes. *)
Lemma pg_munch_fast : forall lo sp m m1 m' (g : G), munch [(lo, sp)] m m1 ->
  munch [(addr (g_self g), addr (g_self g) + 136)] m1 m' ->
  munch ((lo, sp) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros lo sp m m1 m' g MU1 MU2. eapply munch_trans.
  - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I].
  - eapply munch_weaken; [|exact MU2]. intros x Hx.
    cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]].
    split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

Lemma pg_mod16 : forall x k, x mod 16 = 0 -> (x - 16 * k) mod 16 = 0.
Proof. intros x k H. rewrite <- (Z.mod_add (x - 16 * k) k 16) by lia. replace (x - 16 * k + k * 16) with x by lia. exact H. Qed.

Theorem gzgetc_gen : forall fn, (gzio_pc fn = GZ_GETC \/ gzio_pc fn = GZ_GETC_) -> 32 + stack_of FGz_read <= stack_of fn ->
  gzgetc_at_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof
    fn.
Proof.
  intros fn Hpc Hst. unfold gzgetc_at_stmt, gz_contract, call_contract. intros f file Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hrok). laws.
  set (B := gzio_pc fn) in *.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct f as [g|].
  2: { (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgetc. apply pg_implM_gret.
    eapply evt_mono; [eapply ggc_null; exact Hpc|]. intros ms' [u1 ->].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|intros g' E; discriminate E].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact I]|].
    split; [lia|]. split; [exact (gz_step_same None 1 ltac:(lia))|]. intros g' E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _ & _ & _ & _ &
                      Ok23 & _ & _ & Ok26).
  unfold in_int in Ok4, Ok18, Ok26.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (glk_hd_any g Hhead) as [jk GK].
  unfold gzgetc. cbv beta iota.
  destruct (not_reading g) eqn:Enr.
  - (* refused by 1.4's entry test: -1, before any frame *)
    apply pg_implM_gret.
    eapply evt_mono.
    { eapply ggc_refused with (A := addr (g_self g)) (B := B) (have := x_have (g_x g)) (nxt := nxt)
        (pos := x_pos (g_x g)) (mode := g_mode g) (ag := g_again g) (err := g_err g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (jk := jk) (how := how) (start := start) (eof := eof) (past := past)
        (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (msg := msg_addr addr g)
        (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact Hpc | exact GK | exact (pi_refused g Enr) | exact HAlo | lia]. }
    intros ms' (u1 & u2 & u3 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hrok].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact Hf0]|].
    split; [lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
  - (* reading, no stall: the frame, then the body *)
    destruct (pi_reading g Enr) as [Hm Hgo].
    pose proof (ER_AG g Her Hm) as Hag0.
    assert (Hok3 : g_err g = 0 \/ g_err g = -5 \/ x_have (g_x g) <> 0).
    { destruct Hgo as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| contradiction| right; right; exact E]. }
    rewrite (pi_unstall0 gops g Hag0).
    apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta.
    destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob8 & _).
    pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GK0.
    rewrite Hm, Hag0 in GK0.
    eapply implM_evt.
    { eapply ggc_togo with (A := addr (g_self g)) (lo := lo) (B := B) (have := x_have (g_x g)) (nxt := nxt)
        (pos := x_pos (g_x g)) (err := g_err g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g)
        (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g) (how := how)
        (start := start) (eof := eof) (past := past) (level := g_level g) (strategy := g_strategy g) (reset := rst)
        (skip := skip) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact Hpc | exact STK | exact GK0 | exact Hok3 | exact MI | exact HAlo | lia]. }
    intros ms1 (b1 & b2 & b3 & m1 & j & -> & FR & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit; lia).
    assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)).
    { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU1| exact WM1|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
    + (* nothing pending: gz_read(state, sp + 15, 1), which reads nothing *)
      replace (negb (x_have (g_x g) =? 0)) with false by (rewrite Hh0; reflexivity). cbv iota.
      apply pg_implM_gbind'.
      pose proof GH1 as GH0. rewrite Hh0 in GH0.
      eapply implM_evt.
      { eapply ggc_toread with (A := addr (g_self g)) (B := B) (nxt := nxt) (pos := x_pos (g_x g)) (ag := 0)
          (err := g_err g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
          (inp := inp) (outp := outp) (direct := g_direct g) (jk := g_junk g) (how := how) (start := start)
          (eof := eof) (past := past) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
          (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
          first [exact Hpc | exact GH0]. }
      intros ms2 ->.
      pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
        as Henv1.
      pose proof (Lloc c s m m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
      pose proof (READ0C g (addr (g_self g)) (bv_unsigned sp + -32 + 15) 1 ltac:(lia) Hh0 ltac:(lia)) as RC.
      unfold gz_contract, call_contract in RC.
      eapply implM_mono.
      { change (wz GZ_RD) with (wz (gzio_pc FGz_read)).
        eapply RC; [exact Henv1| | rewrite Hsp'; lia| rewrite Hsp'; exact (pg_mod16 _ 2 Hsp)| exact Hfc].
        cbv beta. split; [unfold rd_live; exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok)))|].
        split; reflexivity. }
      intros [g1 got] s' ms' Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as (Ec0 & Egot & (Hgf2 & Her1 & Hrok1) & Hm1 & Hused & Hfd1 & Hp1). cbn [fst snd] in *. subst got c0.
      assert (Hgf2' : gzh s' m2 (addr (g_self g)) (Some g1)) by exact Hgf2.
      rewrite ret_pc_even by (destruct Hpc as [E|E]; rewrite E; unfold GZ_GETC, GZ_GETC_; lia).
      assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                      bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 16 j; C8 s0; C8 ra]) -> m2 x = m1 x).
      { intros x Hx. change (Z.of_nat (cells_size [CB 16 j; C8 s0; C8 ra])) with 32 in Hx.
        eapply Labove; [exact Hfr2| rewrite Hsp'; lia| exact I]. }
      pose proof (pa_rw_cells_eq psegs m1 m2 _ _ FR FRE) as FR2.
      destruct (rap_split16 _ _ _ _ _ FR2) as (j1 & b & FR3).
      pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
      replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
      destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
      cbv beta iota. apply pg_implM_gret.
      eapply evt_mono.
      { eapply ggc_after with (lo := lo) (B := B) (got := 0) (j := j1) (b := b);
          first [exact Hpc | exact FR3 | exact STK2 | exact MI2 | (left; reflexivity) | lia]. }
      intros ms3 (u1 & u2 & m3 & -> & MU3 & WM3 & MI3 & STK3).
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
      pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 32 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
      pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo s m _ Henv2 Henv ltac:(rewrite Hsp'; lia)
                    ltac:(rewrite Hsp'; exact STKt)) as Henv4.
      assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g1))) m2 m3).
      { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [exact Hx| exact I]. }
      destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
      split; [exact Henv5|].
      pose proof (Lmono c s s' m1 m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite Hsp'; lia) (fun x H => H))
        as Fr2.
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Hfr5)|].
      split; [apply keeps_nil|].
      cbn [fst snd]. split; [|exact Hrok1].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
      { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf2'| exact Eain1| exact MU3| exact WM3|].
        pose proof (law_below _ _ _ _ _ _ _ Henv2) as Hb.
        change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks g1)) in Hb.
        eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I]. }
      split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
      split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1| split; [lia| lia]]].
    + (* a byte pending in out: returned at once *)
      replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
      cbv iota zeta. apply pg_implM_gret.
      specialize (Hhv Hh).
      (* the handle at m1 (only the stack was written) *)
      pose proof Hgf1 as Hgf1'. destruct Hgf1' as [[_ Hrel1] _].
      destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 &
                         ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hzst1 & Hdisj1 & Hrng1).
      assert (L161 : (16 <= length pad01)%nat) by (eapply head_cells_pad0_len; exact Hhead1).
      pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead1) as GK1.
      rewrite Hm in GK1.
      assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
      pose proof Hfields1 as (_ & Fout & Fnxt & _).
      destruct (Fout Hol) as (po & Eout & Eoutp).
      pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
      pose proof Hmem1 as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
      pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out. cbv iota in Hlo_out.
      assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g))).
      { apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
      assert (Dpo : addr (g_self g) + GZ_STATE_SIZE <= addr po \/ addr po + zlen (b_data (g_out g)) <= addr (g_self g)).
      { pose proof Hdisj1 as D.
        change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                              :: fp_of addr (gz_owned dblocks iblocks g))) in D.
        destruct D as [D _]. rewrite Forall_forall in D. pose proof (D _ Hpo) as D'. cbn [fst snd] in D'. lia. }
      assert (Rpo : 0 < addr po /\ addr po + zlen (b_data (g_out g)) < 2 ^ 63).
      { pose proof Hrng1 as R. rewrite Forall_forall in R.
        assert (Hpo' : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
        { change (In (addr po, addr po + zlen (b_data (g_out g)))
                     ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
          right. exact Hpo. }
        exact (R _ Hpo'). }
      cbn [fst snd] in Rpo.
      assert (Hxn : 0 <= x_next (g_x g) < zlen (b_data (g_out g))) by lia.
      (* the byte at next *)
      destruct (pr_u8arr_split m1 outp1 (gz_bytes (b_data (g_out g))) (x_next (g_x g)) Hob
                  ltac:(unfold gz_bytes; rewrite length_map; unfold zlen in Hxn; lia)) as [_ Hrest].
      rewrite (pg_skipn_cons (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) ltac:(unfold zlen in Hxn; lia)) in Hrest.
      destruct (pr_u8arr_split m1 (outp1 + x_next (g_x g)) _ 1 Hrest ltac:(cbn [length]; lia)) as [Hc _].
      change (Z.to_nat 1) with 1%nat in Hc. cbn [firstn] in Hc.
      pose proof (pg_cb1 _ _ _ Hc) as Hb1. rewrite <- Enxt in Hb1.
      pose proof (Hroom g eq_refl) as Hroom'. unfold POS_MAX in Hroom'.
      assert (Hpos1 : x_pos (g_x g) + 1 <= POS_MAX).
      { unfold POS_MAX. destruct (g_seek g =? 0); lia. }
      assert (Hc8 : 0 <= lget (b_data (g_out g)) (x_next (g_x g)) < 256)
        by exact (pg_nth_byte (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) Hob8).
      eapply evt_mono.
      { eapply ggc_fast with (A := addr (g_self g)) (lo := lo) (B := B) (have := x_have (g_x g)) (nxt := nxt1)
          (pos := x_pos (g_x g)) (ag := g_again g) (err := g_err g)
          (b := Z_to_bv 8 (lget (b_data (g_out g)) (x_next (g_x g)))) (j := j)
          (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp1)
          (outp := outp1) (direct := g_direct g) (jk := g_junk g) (how := how1) (start := start1) (eof := eof1)
          (past := past1) (level := g_level g) (strategy := g_strategy g) (reset := rst1) (skip := skip1)
          (msg := msg_addr addr g) (pa := firstn 4 pad01) (pd := firstn 4 (skipn 12 pad01)) (pad1 := pad11);
          first [exact Hpc | exact FR | exact STK1 | exact GK1 | exact Hb1 | exact MI1 | exact HAlo |
                 (unfold POS_MAX in Hpos1; lia) | lia | (unfold POS_MAX in *; lia)]. }
      intros ms' (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & m' & -> & GH' & MU & WM & MI' &
                  STK').
      assert (GHm : rw_cells psegs m' (addr (g_self g))
                      (gz_head (x_have (g_x (pr_upd g 1))) (nxt1 + 1) (x_pos (g_x (pr_upd g 1))) (g_mode (pr_upd g 1))
                               (g_fd (pr_upd g 1)) (addr (fst (g_path (pr_upd g 1)))) (g_size (pr_upd g 1))
                               (g_want (pr_upd g 1)) inp1 outp1 (g_direct (pr_upd g 1)) how1 start1 eof1 past1
                               (g_level (pr_upd g 1)) (g_strategy (pr_upd g 1)) rst1 skip1 (g_seek (pr_upd g 1))
                               (g_err (pr_upd g 1)) (msg_addr addr (pr_upd g 1)) (pad0_14 (pr_upd g 1) pad01) pad11)).
      { apply (glk_hd_to (pr_upd g 1)); [exact Hm| exact L161|].
        cbn [pr_upd set_pos set_have set_xnext set_x g_x g_mode g_fd g_path g_size g_want g_direct g_junk g_again
             g_level g_strategy g_seek g_err g_msg g_self x_have x_pos x_next].
        rewrite Hm. exact GH'. }
      assert (Hzs' : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM)
                       (zs_head ni1 (s_ain (g_strm (pr_upd g 1))) ti1 no1 ao1 to1 p11 p21)).
      { eapply rw_cells_transport; [exact Hzs1| exact MU| exact WM|].
        change (Z.of_nat (cells_size (zs_head ni1 (s_ain (g_strm g)) ti1 no1 ao1 to1 p11 p21))) with 48.
        cbn [disjoint_from]. unfold GZ_OFF_STRM. split; [lia| exact I]. }
      assert (Hgf' : gzh s m' (addr (g_self g)) (Some (pr_upd g 1))).
      { eapply (pr_rel_hd addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame s m1 m' g (pr_upd g 1) (addr (g_self g)) nxt1 (nxt1 + 1) inp1 outp1 start1
                  skip1 skip1 ni1 no1 no1 ti1 to1 how1 eof1 past1 past1 rst1 ao1 ao1 pad01 pad11 p11 p21);
          first [reflexivity
                | exact (pr_upd_ok g 1 Hgok (fun H => Hhv) ltac:(lia) Hpos1)
                | exact Hnz | exact Hhi | exact Hfields1 | exact Hmem1 | exact Hzst1 | exact Hdisj1 | exact Hrng1
                | (eapply munch_weaken; [|exact MU]; intros x Hx; cbn [outside] in Hx |- *; destruct Hx as [Hx _];
                   split; [lia| exact I])
                | exact WM | exact GHm | exact Hzs'
                | exact (pr_upd_fields addr g 1 inp1 outp1 nxt1 start1 skip1 ni1 no1 how1 eof1 past1 rst1 ao1
                           Hfields1 Hm ltac:(lia))
                | exact Eain
                | lia ]. }
      destruct (Lown c s m m' _ sp tp lo Henv (pg_munch_fast lo (bv_unsigned sp) m m1 m' g MU1 MU)
                  (wmono_trans _ _ _ _ WM1 WM) MI') as [Henv' Hfr'].
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
      split; [exact Henv'|]. split; [exact Hfr'|]. split; [apply keeps_nil|].
      cbn [fst snd]. split.
      * unfold res_api, res_file. cbn [fst snd].
        split; [split; [rewrite pa_gzw_wz; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                        apply Z.mod_small; exact Hc8| exact Hgf']|].
        split; [lia|]. split; [|exact (pf_api_read (pr_upd g 1) (pr_upd_er g 1 Her Hm ltac:(lia)) Hm)].
        split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
        split; [reflexivity|]. split; [reflexivity|]. unfold gz_used.
        cbn [pr_upd set_pos set_have set_xnext set_x g_x g_seek g_skip x_pos x_have x_next].
        destruct (g_seek g =? 0); lia.
      * exact (pr_rd_same rd_eof g (pr_upd g 1) s Hrok eq_refl eq_refl).
Qed.

Theorem gzgetc_ok :
  32 + stack_of FGz_read <= stack_of FGzgetc ->
  gzgetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof. intros H. apply gzgetc_gen; [left; reflexivity| exact H]. Qed.

Theorem gzgetc__ok :
  32 + stack_of FGz_read <= stack_of FGzgetc_ ->
  gzgetc__stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof. intros H. apply gzgetc_gen; [right; reflexivity| exact H]. Qed.

End Getc.
