(* SPDX-License-Identifier: MIT *)
(** * GzU.UPApi — U4, on the UBSan image ([usegs]), ported from GzR.PApi — gzread and gzfread (zlib 1.3.1 gzread.c) on gzio_fuzzer's image: their contracts

    [gzread_ok] proves [GzReadContracts.gzread_stmt], [gzfread_ok] [gzfread_stmt], over GzR/RApi.v's
    segments and gz_read's contract ([gz_read_stmt], a section hypothesis: GzR/PRead.v's [gz_read_ok]).
    The caller's buffer is passed on to gz_read below the API function's own frame, so the proofs take
    [GzEnvLaws.law_client_sp] (the caller's memory stays the caller's at a lower sp). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RLook RFetch RRead RApi PAvail PFetch
  GlkAny14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGiPcs UReadKit URApi UPAvailKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require URLook UGiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require GiCalls.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Any handle's head as [URLook.glk_hd] (GzR.GlkAny14.glk_hd_any on [usegs]). *)
Lemma glk_hd_any_u : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                          direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells usegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  exists jk, rw_cells usegs m A (URLook.glk_hd have nxt pos mode fd path size want inp outp direct jk how (g_again g) start eof
                                  past level strategy reset skip err msg (firstn 4 p) (firstn 4 (skipn 12 p)) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 H.
  assert (L : (16 <= length p)%nat) by (eapply GzHead14.head_cells_pad0_len; exact H).
  destruct (URLook.glk_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  rewrite (URLook.glk_pad0_split g p L) in H, W.
  destruct (URLook.glk_pad0_4444 g _ _ _ _ L1 L2 L3 L4) as (E1 & E2 & E3 & E4).
  unfold gz_head in H, W. rewrite E1, E2, E3, E4 in H, W.
  set (B := if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 p)) in H, W.
  assert (LB : length B = 4%nat) by (unfold B; destruct (g_mode g =? GZ_READ); [apply GzHead14.le4_length14| exact L2]).
  exists (bv_unsigned (le_bytes_to_word B)).
  eapply UGiKit.gi_cells_recast; [exact H| |].
  - unfold URLook.glk_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold URLook.glk_hd. cbn [cells_bytes cbytes]. rewrite Z_to_bv_bv_unsigned, (GiCalls.gi_le4_bytes B LB). reflexivity.
Qed.

Arguments glk_hd_any_u {ptr DS IS} g {m A have nxt pos mode fd path size want inp outp direct how start eof past level
                      strategy reset skip seek err msg p pad1} _.

Section Api.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs0 : 0 <= stack_of FGz_read.
Hypothesis Hsr : 48 + stack_of FGz_read <= stack_of FGzread.
Hypothesis Hsf : 48 + stack_of FGz_read <= stack_of FGzfread.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis CLSP : law_client_sp client.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis READC :
  gz_read_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
(** A read handle has no stall: gz_er's slot 16 ((R)). *)
Lemma ER_AG : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> g_again g = 0.
Proof using.
  intros g H Hm. destruct (H g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  exact Hag.
Qed.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pi_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pi_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pi_client_stack : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof using CLAWS frame. exact (proj2 (proj2 CLAWS)). Qed.

(** The handle survives writes that miss what it owns, any input being in [in] ([src_ok]). *)
Lemma pi_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> src_ok g -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof using zri_frame zrd_frame.
  intros s m m' file g W [[Hfile Hrel] Hok] Hs Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hs| exact Hmu| exact Hwm| exact HW].
Qed.

(** The caller's buffer is still an array after writes that miss it. *)
Lemma pi_arr_away : forall (m m' : mem) Bf n W, rd_arr usegs m Bf n -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W Bf n -> rd_arr usegs m' Bf n.
Proof using.
  intros m m' Bf n W (bs & Hl & Hu) MU WM D. exists bs. split; [exact Hl|].
  eapply u8arr_transport; [exact Hu| exact MU| exact WM|]. rewrite Hl. exact D.
Qed.

(** 1.4's [not_reading g] in the code's terms: [RApi.api_refused] of the four entry words. *)
Lemma pi_refused : forall g : G, not_reading g = true ->
  api_refused (g_mode g) (g_err g) (g_again g) (x_have (g_x g)).
Proof using.
  intros g H. unfold not_reading, read_blocked in H. unfold api_refused.
  apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E in H. cbv in H. discriminate H.
  - right. apply andb_true_iff in H. destruct H as [H H4]. apply andb_true_iff in H. destruct H as [H1 H3].
    apply negb_true_iff, orb_false_iff in H1. destruct H1 as [H1 H2].
    apply Z.eqb_neq in H1, H2. apply Z.eqb_eq in H3, H4. unfold Z_OK, Z_BUF_ERROR in H1, H2.
    repeat split; assumption.
Qed.

Lemma pi_reading : forall g : G, not_reading g = false ->
  g_mode g = GZ_READ /\ (g_err g = 0 \/ g_err g = -5 \/ g_again g <> 0 \/ x_have (g_x g) <> 0).
Proof using.
  intros g H. unfold not_reading, read_blocked in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff, Z.eqb_eq in H1. split; [exact H1|].
  apply andb_false_iff in H2. destruct H2 as [H2|H2].
  - apply andb_false_iff in H2. destruct H2 as [H2|H2].
    + apply negb_false_iff, orb_true_iff in H2. destruct H2 as [H2|H2]; apply Z.eqb_eq in H2;
        unfold Z_OK, Z_BUF_ERROR in H2; [left| right; left]; exact H2.
    + right; right; left. apply Z.eqb_neq in H2. exact H2.
  - right; right; right. apply Z.eqb_neq in H2. exact H2.
Qed.

(** No stall: the clear is [ret]. *)
Lemma pi_unstall0 : forall g : G, g_again g = 0 -> read_unstall gops g = gret gops g.
Proof using. intros g H. unfold read_unstall. rewrite H. reflexivity. Qed.

Lemma pi_mod16 : forall x k, x mod 16 = 0 -> (x - 16 * k) mod 16 = 0.
Proof using. intros x k H. rewrite <- (Z.mod_add (x - 16 * k) k 16) by lia. replace (x - 16 * k + k * 16) with x by lia. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* gzread                                                                    *)
(* ------------------------------------------------------------------------- *)

Theorem gzread_ok :
  gzread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
Proof using READC zri_frame zrd_frame CLSP law_below law_img CLAWS LAWS Halign Hsr Hs0 gbind_mbind gret_mret.
  unfold gzread_stmt, gz_contract, call_contract. intros f file Bf len Hlen Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Ha1 & Ha2 & Hbuf & Hrok). subst a1 a2. laws.
  change (wz (gzio_pc_u FGzread)) with (wz GZ_RDAPI).
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  pose proof (pi_client_stack c s m _ sp tp lo Bf len Henv Hcl) as HBfs.
  destruct f as [g|].
  2: { (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzread. apply pi_implM_gret.
    eapply evt_mono; [eapply URApi.gzr_null; first [exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK').
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own None)) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|split; [intros g' E; discriminate E| split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]]].
    2: { eapply pi_arr_away; [exact (ex_intro _ bs (conj Hbl Hbs))| exact MU| exact WM|].
         cbn [disjoint_from]. split; [lia| exact I]. }
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact I]|].
    split; [lia|]. split; [exact (gz_step_same None len ltac:(lia))|]. intros g' E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  assert (HWfr : forall m', munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' -> gzh s m' (addr (g_self g)) (Some g)).
  { intros m' MU WM. eapply pi_gzf_away; [exact Hf0| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _ & _ & _ & _ &
                      _ & _ & _ & Ok26).
  unfold in_int in Ok4, Ok18, Ok26.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (glk_hd_any_u g Hhead) as [jk GK].
  unfold gzread. cbv beta iota.
  destruct (not_reading g) eqn:Enr.
  - (* refused by 1.4's entry test: -1 *)
    apply pi_implM_gret.
    eapply evt_mono.
    { eapply URApi.gzr_refused with (A := addr (g_self g)) (lo := lo) (have := x_have (g_x g)) (nxt := nxt)
        (pos := x_pos (g_x g)) (mode := g_mode g) (ag := g_again g) (err := g_err g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (jk := jk) (how := how) (start := start) (eof := eof) (past := past)
        (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (msg := msg_addr addr g)
        (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact STK | exact GK | exact MI | exact (pi_refused g Enr) | lia]. }
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK').
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|split; [exact Hrok| split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]]].
    2: { eapply pi_arr_away; [exact (ex_intro _ bs (conj Hbl Hbs))| exact MU| exact WM|].
         cbn [disjoint_from]. split; [lia| exact I]. }
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact (HWfr m' MU WM)]|].
    split; [lia|]. split; [exact (gz_step_same (Some g) len ltac:(lia))| exact Hapi].
  - (* reading, no stall: gz_read(state, buf, len) *)
    destruct (pi_reading g Enr) as [Hm Hgo].
    pose proof (ER_AG g Her Hm) as Hag0.
    assert (Hok3 : g_err g = 0 \/ g_err g = -5 \/ x_have (g_x g) <> 0).
    { destruct Hgo as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| contradiction| right; right; exact E]. }
    rewrite (pi_unstall0 g Hag0).
    apply pi_implM_gbind'. apply pi_implM_gret. apply evt_done. cbv beta.
    destruct (Z.gtb_spec len INT_MAX) as [Hgt|_]; [unfold INT_MAX in Hgt; lia|]. cbv iota.
    destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
    rewrite Hm, Hag0 in GK.
    apply pi_implM_gbind'.
    eapply implM_evt.
    { eapply URApi.gzr_toread with (A := addr (g_self g)) (lo := lo) (len := len) (buf := Bf) (have := x_have (g_x g))
        (nxt := nxt) (pos := x_pos (g_x g)) (err := g_err g) (fd := g_fd g) (path := addr (fst (g_path g)))
        (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (jk := jk)
        (how := how) (start := start) (eof := eof) (past := past) (level := g_level g) (strategy := g_strategy g)
        (reset := rst) (skip := skip) (msg := msg_addr addr g) (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0))
        (pad1 := pad1);
        first [exact STK | exact GK | exact Hok3 | exact MI | lia]. }
    intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & j & -> & FR & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit; lia).
    assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -48)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
      as Henv1.
    pose proof (Lloc c s m m1 sp [(Bf, Bf + len)] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
    assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)) by exact (HWfr m1 MU1 WM1).
    assert (Hbs1 : u8arr usegs m1 Bf bs).
    { eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (Hcl1 : client c s (wz (bv_unsigned sp + -48)) Bf len).
    { apply (CLSP c s sp _ Bf len Hcl). rewrite Hsp'. lia. }
    pose proof (READC g (addr (g_self g)) Bf len Hlen Hroom) as RC. unfold gz_contract, call_contract in RC.
    eapply implM_mono.
    { change (wz GZ_RD) with (wz (gzio_pc_u FGz_read)).
      eapply RC; [exact Henv1| | rewrite Hsp'; lia| rewrite Hsp'; exact (pi_mod16 _ 3 Hsp)| exact Hfc].
      cbv beta. split; [unfold rd_live; exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok)))|].
      split; [reflexivity|]. split; [reflexivity|].
      unfold rd_buf. exact (conj HBf0 (conj HBf63 (conj Hcl1 (ex_intro _ bs (conj Hbl Hbs1))))). }
    intros [g1 got] s' ms' Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as (Ec0 & (Hgf2 & Her1 & Hrok1) & Hb2 & Hm1 & Hused & Hgl & Hall & Hfd1 & Hp1). cbn [fst snd] in *.
    assert (Hgf2' : gzh s' m2 (addr (g_self g)) (Some g1)) by exact Hgf2.
    assert (Hz0 : 0 <= zlen got) by (unfold zlen; lia).
    pose proof (ER_AG g1 Her1 Hm1) as Hag1.
    rewrite ret_pc_even by (unfold PC_GZR_RET; lia). subst c0.
    (* the frame survives the call *)
    assert (FRE : forall x : word, bv_unsigned sp + -48 <= bv_unsigned x <
                    bv_unsigned sp + -48 + Z.of_nat (cells_size [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) ->
                    m2 x = m1 x).
    { intros x Hx. change (Z.of_nat (cells_size [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 48 in Hx.
      eapply Labove; [exact Hfr2| rewrite Hsp'; lia|]. cbn [outside]. split; [lia| exact I]. }
    pose proof (pa_rw_cells_eq usegs m1 m2 _ _ FR FRE) as FR2.
    pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
    replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in STK2 by lia.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
    pose proof Hgf2' as Hgf20. destruct Hgf2' as [[Hfa Hrela] Hoka]. destruct (Hoka g1 eq_refl) as [Hgoka _].
    pose proof Hgoka as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Okerr & _).
    unfold in_int in Okerr.
    destruct Hrela as (nx & ip & op & st & sk & ni' & no' & ti' & to' & hw & eo & pa & rs & ao' & q0 & q1 & r1 & r2 &
                       Hh & _).
    pose proof (URLook.glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hh) as GH2.
    rewrite Hm1, Hag1 in GH2.
    destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
    (* the model's result: the C value the machine computes (no stall: again is 0) *)
    cbv beta iota zeta. rewrite Hag1. change (negb (0 =? 0)) with false. rewrite andb_false_r. cbv iota.
    set (rv := if (zlen got =? 0) && negb ((g_err g1 =? 0) || (g_err g1 =? -5)) then -1 else zlen got).
    assert (Erv : forall Q ms, evt usegs (Q (Some g1, rv, got) s') ms ->
                    implM usegs (if (zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR))
                                 then gret gops (Some g1, -1, got) else gret gops (Some g1, zlen got, got)) s' Q ms).
    { intros Q ms H. unfold Z_OK, Z_BUF_ERROR. unfold rv in H.
      destruct ((zlen got =? 0) && negb ((g_err g1 =? 0) || (g_err g1 =? -5))); apply pi_implM_gret; exact H. }
    apply Erv. clear Erv.
    assert (Hrv : rv = -1 \/ 0 <= rv < 2 ^ 31).
    { unfold rv. destruct ((zlen got =? 0) && negb ((g_err g1 =? 0) || (g_err g1 =? -5))); lia. }
    (* the machine's return: gzr_got (bytes) or gzr_got0 (none) *)
    assert (HM : evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
                   ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6)
                            F2 (ret_pc ra) fc2 None m' (seg_rom usegs)
                   /\ munch [(lo, bv_unsigned sp)] m2 m' /\ wmono usegs m2 m' /\ mem_inv usegs m'
                   /\ stk usegs m' lo (bv_unsigned sp))
                 (MS (mkR (wz PC_GZR_RET) (wz (bv_unsigned sp + -48)) gp tp v0 v1 v2 (wz (addr (g_self g))) (wz (-1))
                          (wz (zlen got)) c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
                     F2 (wz PC_GZR_RET) fc2 None m2 (seg_rom usegs))).
    { destruct (Z.eq_dec (zlen got) 0) as [Z0|NZ].
      - assert (Erv0 : rv = if (g_err g1 =? 0) || (g_err g1 =? -5) then 0 else -1).
        { unfold rv. rewrite Z0. cbn [Z.eqb andb]. destruct ((g_err g1 =? 0) || (g_err g1 =? -5)); reflexivity. }
        rewrite Erv0. rewrite Z0.
        eapply URApi.gzr_got0 with (ra := ra) (sp := sp) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (m := m2) (F := F2) (fc := fc2) (A := addr (g_self g)) (lo := lo) (have := x_have (g_x g1)) (nxt := nx)
          (pos := x_pos (g_x g1)) (err := g_err g1) (j := j) (fd := g_fd g1) (path := addr (fst (g_path g1)))
          (size := g_size g1) (want := g_want g1) (inp := ip) (outp := op) (direct := g_direct g1) (jk := g_junk g1)
          (how := hw) (start := st) (eof := eo) (past := pa) (level := g_level g1) (strategy := g_strategy g1)
          (reset := rs) (skip := sk) (msg := msg_addr addr g1) (pa := firstn 4 q0) (pd := firstn 4 (skipn 12 q0))
          (pad1 := q1);
          first [exact FR2 | exact STK2 | exact GH2 | exact MI2 | lia].
      - assert (Erv1 : rv = zlen got).
        { unfold rv. replace (zlen got =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). reflexivity. }
        rewrite Erv1.
        eapply URApi.gzr_got with (A := addr (g_self g)) (lo := lo) (got := zlen got) (j := j);
          first [exact FR2 | exact STK2 | exact MI2 | lia]. }
    eapply evt_mono; [exact HM|].
    intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & STK3).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
    (* env: the frame pops, then gzread's own frame writes *)
    pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 48 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
    pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -48)) tp lo s m _ Henv2 Henv ltac:(rewrite Hsp'; lia)
                  ltac:(rewrite Hsp'; exact STKt)) as Henv4.
    assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g1))) m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
    split; [exact Henv5|].
    pose proof (Lmono c s s' m1 m2 sp (wz (bv_unsigned sp + -48)) [(Bf, Bf + len)] [(Bf, Bf + len)] Hfr2
                  ltac:(rewrite Hsp'; lia) (fun x H => H)) as Fr2.
    pose proof (Lmono c s' s' m2 m3 sp sp [] [(Bf, Bf + len)] Hfr5 ltac:(lia) (fun x _ => I)) as Fr3.
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Fr3)|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|split; [exact Hrok1| split]].
    3: { eapply pi_arr_away; [exact Hall| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [lia| exact I]. }
    + unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
      { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf20| exact Eain1| exact MU3| exact WM3|].
        pose proof (law_below _ _ _ _ _ _ _ Henv2) as Hb.
        change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks g1)) in Hb.
        eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
        split; [lia| exact I]. }
      split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
      split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1|]].
      split; [eapply Z.le_trans; [exact Hused| apply Z.add_le_mono_r, Z.le_max_r]| lia].
    + eapply bytes_at_transport; [exact Hb2| exact MU3|]. cbn [disjoint_from]. split; [|exact I].
      unfold gz_bytes. rewrite length_map. unfold zlen in Hgl. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzfread                                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem gzfread_ok :
  gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
Proof using READC zri_frame zrd_frame CLSP law_below law_img CLAWS LAWS Halign Hsf Hs0 gbind_mbind gret_mret.
  unfold gzfread_stmt, gz_contract, call_contract. intros f file Bf size nitems Hsz Hni Hsn Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Ha0 & Ha1 & Ha2 & [Hf Ha3] & Hbuf & Hrok). subst a0 a1 a2. laws.
  change (wz (gzio_pc_u FGzfread)) with (wz GZ_FREAD).
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  pose proof (pi_client_stack c s m _ sp tp lo Bf (size * nitems) Henv Hcl) as HBfs.
  assert (Hsn0 : 0 <= size * nitems) by nia.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU0. pose proof (wmono_refl usegs m) as WM0.
  destruct f as [g|].
  2: { (* NULL: 0 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a3.
    unfold gzfread. apply pi_implM_gret.
    eapply evt_mono; [eapply URApi.gzf_null; first [exact STK | exact MI | lia]|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK').
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own None)) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|split; [intros g' E; discriminate E| split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]]].
    2: { eapply pi_arr_away; [exact (ex_intro _ bs (conj Hbl Hbs))| exact MU| exact WM|].
         cbn [disjoint_from]. split; [lia| exact I]. }
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact I]|].
    split; [lia|]. split; [exact (gz_step_same None (size * nitems) Hsn0)|]. intros g' E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a3.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  assert (HWfr : forall m', munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' -> gzh s m' (addr (g_self g)) (Some g)).
  { intros m' MU WM. eapply pi_gzf_away; [exact Hf0| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _ & _ & _ & _ &
                      _ & _ & _ & Ok26).
  unfold in_int in Ok4, Ok18, Ok26.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (glk_hd_any_u g Hhead) as [jk GK].
  (* a call that leaves the handle as it was, 0 *)
  assert (Hsame : forall m', munch [(lo, bv_unsigned sp)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
            forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
            gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(Bf, Bf + size * nitems)] []
              (fun r => own (fst (fst r)))
              (fun r s' m' a0' => res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g)
                                    (size * nitems) (addr (g_self g)) (fst r) s' m' a0'
                                  /\ rd_ok rd_eof (fst (fst r)) s' /\ bytes_at usegs m' Bf (gz_bytes (snd r))
                                  /\ rd_arr usegs m' Bf (size * nitems))
              (Some g, 0, []) s
              (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz 0) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                  F (ret_pc ra) fc None m' (seg_rom usegs))).
  { intros m' MU WM MI' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6.
    assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
    { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx| exact I]. }
    destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI') as [Henv' Hfr'].
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|split; [exact Hrok| split; [unfold gz_bytes; cbn [map]; apply bytes_at_nil; lia|]]].
    2: { eapply pi_arr_away; [exact (ex_intro _ bs (conj Hbl Hbs))| exact MU| exact WM|].
         cbn [disjoint_from]. split; [lia| exact I]. }
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact (HWfr m' MU WM)]|].
    split; [lia|]. split; [exact (gz_step_same (Some g) (size * nitems) Hsn0)| exact Hapi]. }
  unfold gzfread. cbv beta iota zeta.
  destruct (not_reading g) eqn:Enr.
  - (* refused by 1.4's entry test: 0, before any frame *)
    apply pi_implM_gret.
    eapply evt_mono.
    { eapply URApi.gzf_refused with (lo := lo) (ra := ra) (sp := sp) (m := m) (F := F) (fc := fc) (A := addr (g_self g)) (have := x_have (g_x g)) (nxt := nxt)
        (pos := x_pos (g_x g)) (mode := g_mode g) (ag := g_again g) (err := g_err g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (jk := jk) (how := how) (start := start) (eof := eof) (past := past)
        (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (msg := msg_addr addr g)
        (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact Hal | exact STK | exact GK | exact MI | exact (pi_refused g Enr) | lia | (match goal with |- ?G => exact (I : G -> False) end)]. }
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK').
    exact (Hsame m' MU WM MI' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6).
  - (* reading, no stall: the frame, then the size tests *)
    destruct (pi_reading g Enr) as [Hm Hgo].
    pose proof (ER_AG g Her Hm) as Hag0.
    assert (Hok3 : g_err g = 0 \/ g_err g = -5 \/ x_have (g_x g) <> 0).
    { destruct Hgo as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| contradiction| right; right; exact E]. }
    rewrite (pi_unstall0 g Hag0).
    apply pi_implM_gbind'. apply pi_implM_gret. apply evt_done. cbv beta zeta.
    rewrite Hm, Hag0 in GK.
    replace ((nitems * size) mod 2 ^ 64) with (size * nitems) by (rewrite Z.mul_comm; symmetry; apply Z.mod_small; lia).
    replace (negb (size =? 0) && negb ((size * nitems) / size =? nitems)) with false.
    2: { destruct (Z.eq_dec size 0) as [E|E]; [subst size; reflexivity|].
         rewrite (Z.mul_comm size nitems), Z.div_mul by exact E. rewrite Z.eqb_refl. cbn [negb andb].
         rewrite andb_false_r. reflexivity. }
    cbv iota.
    eapply implM_evt.
    { eapply URApi.gzf_togo with (A := addr (g_self g)) (lo := lo) (buf := Bf) (sz := size) (ni := nitems)
        (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (err := g_err g) (fd := g_fd g)
        (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
        (direct := g_direct g) (jk := jk) (how := how) (start := start) (eof := eof) (past := past)
        (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (msg := msg_addr addr g)
        (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
        first [exact Hal | exact STK | exact GK | exact Hok3 | exact MI | lia]. }
    intros ms1 (b4 & b5 & m1 & j & -> & FR & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit; lia).
    destruct (Z.eq_dec (size * nitems) 0) as [E0|E0].
    + (* nothing to read: 0 *)
      replace (size * nitems =? 0) with true by (symmetry; apply Z.eqb_eq; exact E0). cbv iota. apply pi_implM_gret.
      eapply evt_mono.
      { eapply URApi.gzf_none with (lo := lo) (buf := Bf) (sz := size) (ni := nitems) (j := j);
          first [exact FR | exact STK1 | exact MI1 | lia]. }
      intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4' & b5' & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & STK').
      exact (Hsame m' (munch_trans _ _ _ _ MU1 MU) (wmono_trans _ _ _ _ WM1 WM) MI'
               u0 u1 u2 b1 b2 b3 b4' b5' b6 b7 u3 u4 u5 u6).
    + (* gz_read(state, buf, size * nitems) *)
      replace (size * nitems =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0). cbv iota.
      assert (Es : 0 < size) by (destruct (Z.eq_dec size 0) as [->|]; [lia| lia]).
      assert (En : 0 < nitems) by (destruct (Z.eq_dec nitems 0) as [->|]; [lia| lia]).
      destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
      apply pi_implM_gbind'.
      eapply implM_evt.
      { eapply URApi.gzf_toread with (A := addr (g_self g)) (buf := Bf) (sz := size) (ni := nitems); lia. }
      intros ms2 (b4' & ->).
      assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
      { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [exact Hx| exact I]. }
      pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -48)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
        as Henv1.
      pose proof (Lloc c s m m1 sp [(Bf, Bf + size * nitems)] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia]))
        as Fr1.
      assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)) by exact (HWfr m1 MU1 WM1).
      assert (Hbs1 : u8arr usegs m1 Bf bs).
      { eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (Hcl1 : client c s (wz (bv_unsigned sp + -48)) Bf (size * nitems)).
      { apply (CLSP c s sp _ Bf (size * nitems) Hcl). rewrite Hsp'. lia. }
      pose proof (READC g (addr (g_self g)) Bf (size * nitems) ltac:(lia) Hroom) as RC.
      unfold gz_contract, call_contract in RC.
      eapply implM_mono.
      { change (wz GZ_RD) with (wz (gzio_pc_u FGz_read)).
        eapply RC; [exact Henv1| | rewrite Hsp'; lia| rewrite Hsp'; exact (pi_mod16 _ 3 Hsp)| exact Hfc].
        cbv beta. split; [unfold rd_live; exact (conj (conj Hgf1 eq_refl) (conj Hm (conj Her Hrok)))|].
        split; [reflexivity|]. split; [reflexivity|].
        unfold rd_buf. exact (conj HBf0 (conj HBf63 (conj Hcl1 (ex_intro _ bs (conj Hbl Hbs1))))). }
      intros [g1 got] s' ms' Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as (Ec0 & (Hgf2 & Her1 & Hrok1) & Hb2 & Hm1 & Hused & Hgl & Hall & Hfd1 & Hp1). cbn [fst snd] in *.
      assert (Hgf2' : gzh s' m2 (addr (g_self g)) (Some g1)) by exact Hgf2.
      assert (Hz0 : 0 <= zlen got) by (unfold zlen; lia).
      rewrite ret_pc_even by (unfold PC_GZF_RET; lia). subst c0.
      assert (FRE : forall x : word, bv_unsigned sp + -48 <= bv_unsigned x <
                      bv_unsigned sp + -48 + Z.of_nat (cells_size [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) ->
                      m2 x = m1 x).
      { intros x Hx. change (Z.of_nat (cells_size [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 48 in Hx.
        eapply Labove; [exact Hfr2| rewrite Hsp'; lia|]. cbn [outside]. split; [lia| exact I]. }
      pose proof (pa_rw_cells_eq usegs m1 m2 _ _ FR FRE) as FR2.
      pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
      replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in STK2 by lia.
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
      destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
      cbv beta iota. apply pi_implM_gret.
      eapply evt_mono.
      { eapply URApi.gzf_after with (lo := lo) (got := zlen got) (sz := size) (j := j);
          first [exact FR2 | exact STK2 | exact MI2 | lia]. }
      intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & STK3).
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
      pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 48 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
      pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -48)) tp lo s m _ Henv2 Henv ltac:(rewrite Hsp'; lia)
                    ltac:(rewrite Hsp'; exact STKt)) as Henv4.
      assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g1))) m2 m3).
      { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
        split; [exact Hx| exact I]. }
      destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
      split; [exact Henv5|].
      pose proof (Lmono c s s' m1 m2 sp (wz (bv_unsigned sp + -48)) [(Bf, Bf + size * nitems)] [(Bf, Bf + size * nitems)]
                    Hfr2 ltac:(rewrite Hsp'; lia) (fun x H => H)) as Fr2.
      pose proof (Lmono c s' s' m2 m3 sp sp [] [(Bf, Bf + size * nitems)] Hfr5 ltac:(lia) (fun x _ => I)) as Fr3.
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Fr3)|].
      split; [apply keeps_nil|].
      assert (Hq : 0 <= zlen got / size <= zlen got).
      { split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
      cbn [fst snd]. split; [|split; [exact Hrok1| split]].
      3: { eapply pi_arr_away; [exact Hall| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [lia| exact I]. }
      * unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
        { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf2'| exact Eain1| exact MU3| exact WM3|].
          pose proof (law_below _ _ _ _ _ _ _ Henv2) as Hb.
          change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks g1)) in Hb.
          eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
          split; [lia| exact I]. }
        split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
        split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
        split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1|]].
        split; [eapply Z.le_trans; [exact Hused| apply Z.add_le_mono_r, Z.le_max_r]| lia].
      * eapply bytes_at_transport; [exact Hb2| exact MU3|]. cbn [disjoint_from]. split; [|exact I].
        unfold gz_bytes. rewrite length_map. unfold zlen in Hgl. lia.
Qed.

End Api.
