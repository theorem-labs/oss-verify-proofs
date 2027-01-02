(* SPDX-License-Identifier: MIT *)
(** * GzU.UPDirect — U4, on the UBSan image ([usegs]), ported from GzR.PFetch — gz_fetch's and gzdirect's contracts on the empty-file paths (step c4)

    [GzReadContracts.gz_fetch_stmt] and [gzdirect_stmt] on gzio's image, from the segments of [GzR.RFetch]
    and gz_look's contract ([GzReadContracts.gz_look_stmt], proved in [GzR.PLook]).  On an empty file
    gz_look leaves [how = LOOK], so gz_fetch returns what gz_look returned; gzdirect looks first when the
    read handle is fresh ([how = LOOK], [x.have = 0]) and returns [direct]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook RFetch PAvail.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UReadCalls UGiPcs UPAvailKit URFetch UReadKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A function's frame back to stack. *)
(* pf_frame_stk: redone for the UBSan code in its own U4 file *)

Section RelF.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** 1.4's gz_skip_have does nothing when nothing is pending. *)
Lemma pf_skip_have0 : forall g : G, x_have (g_x g) = 0 -> 0 <= g_skip g ->
  g_seek g = (if g_skip g =? 0 then 0 else 1) -> gz_skip_have g = g.
Proof using.
  intros g Hh Hs Hk. unfold gz_skip_have. rewrite Hh.
  replace (0 >? g_skip g) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  cbn in Hh, Hs, Hk |- *. subst xh. unfold set_skip14. cbn. rewrite Z.sub_0_r, !Z.add_0_r, <- Hk. reflexivity.
Qed.

End RelF.

Section Fetch.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hsf : 48 + stack_of FGz_look <= stack_of FGz_fetch.
Hypothesis Hsf64 : 64 <= stack_of FGz_fetch.
Hypothesis Hsd : 16 + stack_of FGz_look <= stack_of FGzdirect.
Hypothesis Hsd64 : 64 <= stack_of FGzdirect.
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
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis LOOKC :
  gz_look_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pf_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pf_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(* gz_fetch_ok: redone for the UBSan code in its own U4 file *)

(* ------------------------------------------------------------------------- *)
(* gzdirect                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma pf_model_direct_look : forall (g : G) s (Q : option G * Z -> St -> machine_state -> Prop) ms,
  g_mode g = GZ_READ -> g_how g = LOOK -> x_have (g_x g) = 0 ->
  implM usegs (gz_look gops gfuel g) s
    (fun z s' ms' => evt usegs (Q (Some (gz_skip_have (fst z)),
                                   if g_direct (gz_skip_have (fst z)) =? 1 then 1 else 0) s') ms') ms ->
  implM usegs (gzdirect gops gfuel (Some g)) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g s Q ms Hm Hh Hx H. unfold gzdirect. rewrite Hm, Hh, Hx.
  replace ((GZ_READ =? GZ_READ) && (LOOK =? LOOK) && (0 =? 0)) with true by reflexivity. cbv beta iota.
  apply pf_implM_gbind'. apply pf_implM_gbind'. eapply implM_mono; [exact H|]. intros [ga ra] s' ms' Hev.
  cbv beta iota. apply pf_implM_gret. apply evt_done. cbv beta. apply pf_implM_gret. exact Hev.
Qed.

Lemma pf_model_direct_no : forall (g : G) s (Q : option G * Z -> St -> machine_state -> Prop) ms,
  ~ (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0) ->
  evt usegs (Q (Some g, if g_direct g =? 1 then 1 else 0) s) ms ->
  implM usegs (gzdirect gops gfuel (Some g)) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g s Q ms Hn H. unfold gzdirect.
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:E.
  - exfalso. apply Hn. apply andb_true_iff in E. destruct E as [E E3]. apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1, E2, E3. tauto.
  - apply pf_implM_gbind'. apply pf_implM_gret. apply evt_done. cbv beta. apply pf_implM_gret. exact H.
Qed.

(** A read handle in the empty-read state meets [api_ok]. *)
Lemma pf_api_read : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> api_ok (Some g).
Proof using.
  intros g Her Hm g1 E. injection E as <-. destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  split; [intros Ha; exfalso; exact (Ha Eain)|].
  split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw| exact (Her g eq_refl)].
Qed.

Theorem gzdirect_ok :
  gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using LOOKC zri_frame zrd_frame law_below law_img LAWS client Halign Hsd64 Hsd gbind_mbind gret_mret.
  unfold gzdirect_stmt, gz_contract, call_contract. intros f file Hapi. pose proof (api_er f Hapi) as Her.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hrok). laws.
  change (wz (gzio_pc_u FGzdirect)) with (wz GZ_DIRECT).
  destruct f as [g|].
  2: { (* NULL: 0 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzdirect. apply pf_implM_gret. eapply evt_mono; [apply gdr_null|]. intros ms' ->.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|intros g' E; discriminate E].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact I]|].
    split; [lia|]. split; [exact (gz_step_same None 0 ltac:(lia))|]. intros g' E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & _).
  unfold in_int in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hmode|Hmode];
    [destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hx|Hx]; [destruct (Z.eq_dec (g_how g) LOOK) as [Ehow0|Ehow0]|]|].
  - (* a fresh read handle: look first *)
    destruct (Her g eq_refl Hmode) as (Ehow & _ & Eain & _).
    pose proof Hfields as Hf1. destruct Hf1 as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hmode) as (_ & Ehw & _ & _).
    assert (Ehw' : how = LOOK) by (rewrite Ehw; exact Ehow0).
    apply pf_model_direct_look; [exact Hmode| exact Ehow0| exact Hx|].
    pose proof Hhead as GH0. rewrite Hx, Hmode, Ehw' in GH0.
    eapply implM_evt.
    { eapply gdr_to_look with (A := addr (g_self g)) (lo := lo)
        (nxt := nxt) (pos := x_pos (g_x g)) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g)
        (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (start := start) (eof := eof)
        (past := past) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
        (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact STK | exact GH0 | exact MI | lia]. }
    intros ms1 Hat.
    destruct Hat as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                     -> & FR & STK1 & GH1 & MU1 & WM1 & MI1).
    assert (Hsp' : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit; lia).
    assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m1).
    { eapply munch_weaken; [|exact MU1]. intros x Hx'. cbn [outside] in Hx' |- *. destruct Hx' as [Hx' _].
      split; [exact Hx'| exact I]. }
    pose proof (Lpush c s m m1 _ sp (wz (bv_unsigned sp + -16)) tp lo Henv ltac:(rewrite Hsp'; lia) MU1' WM1 MI1)
      as Henv1.
    pose proof (Lloc c s m m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
    assert (Hgf1 : gzh s m1 (addr (g_self g)) (Some g)).
    { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hf0| exact Eain| exact MU1| exact WM1|].
      eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
      split; [lia| exact I]. }
    pose proof (LOOKC g (addr (g_self g)) Hx) as LK. unfold gz_contract, call_contract in LK.
    eapply implM_mono.
    { change (wz GZ_LOOK) with (wz (gzio_pc_u FGz_look)).
      eapply LK; [exact Henv1| | rewrite Hsp'; lia| |exact Hfc].
      - cbv beta. unfold rd_live. exact (conj (conj Hgf1 eq_refl) (conj Hmode (conj Her Hrok))).
      - rewrite Hsp'. rewrite <- (Z.mod_add (bv_unsigned sp - 16) 1 16) by lia.
        replace (bv_unsigned sp - 16 + 1 * 16) with (bv_unsigned sp) by lia. exact Hsp. }
    intros [ga ra'] s' ms' Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as [(Ec0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa _]].
    cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa, Henv2.
    destruct (Hera ga eq_refl Hmga) as (Ehowa & _ & Eaina & _).
    rewrite ret_pc_even by (unfold PC_GDR_LOOK; lia).
    assert (Ehva : x_have (g_x ga) = 0) by (destruct Hposa as (_ & _ & _ & P4 & _); rewrite P4; exact Hx).
    assert (FRE : forall x : word, bv_unsigned sp + -16 <= bv_unsigned x <
                    bv_unsigned sp + -16 + Z.of_nat (cells_size [C8 s0; C8 ra]) -> m2 x = m1 x).
    { intros x Hx'. eapply Labove; [exact Hfr2| rewrite Hsp'; lia| exact I]. }
    pose proof (pa_rw_cells_eq usegs m1 m2 _ _ FR FRE) as FR2.
    pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite Hsp' in STK2.
    replace (bv_unsigned sp - 16) with (bv_unsigned sp + -16) in STK2 by lia.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
    pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka]. destruct (Hoka ga eq_refl) as [Hgoka _].
    pose proof Hgoka as (_ & _ & _ & _ & _ & _ & _ & Okd & _ & _ & _ & _ & _ & _ & _ & Oks & Okk & _).
    unfold in_int in Okd, Oks.
    destruct Hrela as (nx & ip & op & st & sk & ni' & no' & ti' & to' & hw & eo & pa & rs & ao' & q0 & q1 & r1 & r2 &
                       Hh & Hzs' & Hfa' & Hmema & Hza & Hdisja & Hrnga).
    rewrite Eaina in Hzs'. rewrite Ehva in Hh. pose proof Hfa' as (_ & _ & _ & _ & _ & Esk & _).
    cbn [fst snd]. rewrite (pf_skip_have0 ga Ehva ltac:(lia) Okk).
    eapply evt_mono.
    { eapply gdr_after_look0 with (A := addr (g_self g)) (lo := lo) (mode := g_mode ga)
        (how := hw) (nxt := nx) (pos := x_pos (g_x ga)) (fd := g_fd ga) (path := addr (fst (g_path ga)))
        (size := g_size ga) (want := g_want ga) (inp := ip) (outp := op) (direct := g_direct ga) (start := st)
        (eof := eo) (past := pa) (level := g_level ga) (strategy := g_strategy ga) (reset := rs) (skip := sk)
        (seek := g_seek ga) (err := g_err ga) (msg := msg_addr addr ga) (pad0 := pad0_14 ga q0) (pad1 := q1);
        first [exact FR2 | exact STK2 | exact Hh | exact MI2 | lia]. }
    intros ms3 H3.
    destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & STK3 & GH3).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
    pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 16 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
    pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -16)) tp lo s m _ Henv2 Henv ltac:(rewrite Hsp'; lia)
                  ltac:(rewrite Hsp'; exact STKt)) as Henv4.
    assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some ga))) m2 m3).
    { eapply munch_weaken; [|exact MU3]. intros x Hx'. cbn [outside] in Hx' |- *. destruct Hx' as [_ Hx'].
      split; [|exact I]. change (fp_of addr (own (Some ga))) with (gz_fp addr dblocks iblocks ga) in Hx'.
      pose proof (outside_in _ _ _ _ Hx' (in_gzfp_self addr dblocks iblocks ga)) as Hn. rewrite <- Hfa in Hn.
      unfold GZ_STATE_SIZE in Hn. lia. }
    destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
    split; [exact Henv5|].
    pose proof (Lmono c s s' m1 m2 sp (wz (bv_unsigned sp + -16)) [] [] Hfr2 ltac:(rewrite Hsp'; lia) (fun x H => H))
      as Fr2.
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Fr1 Fr2) Hfr5)|].
    split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hroka].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity|]|].
    { split; [|exact Hoka]. cbn [gzf_rel]. split; [exact Hfa|].
      assert (GH3'' : rw_cells usegs m3 (addr (g_self ga))
                (gz_head (x_have (g_x ga)) nx (x_pos (g_x ga)) (g_mode ga) (g_fd ga) (addr (fst (g_path ga)))
                   (g_size ga) (g_want ga) ip op (g_direct ga) hw st eo pa (g_level ga) (g_strategy ga) rs sk
                   (g_seek ga) (g_err ga) (msg_addr addr ga) (pad0_14 ga q0) q1)).
      { rewrite Ehva, <- Hfa. exact GH3. }
      assert (ZP3 : rw_cells usegs m3 (addr (g_self ga) + GZ_OFF_STRM)
                (zs_head ni' (s_ain (g_strm ga)) ti' no' ao' to' r1 r2)).
      { rewrite Eaina, <- Hfa. apply (pa_rw_cells_eq usegs m2 m3 _ _ Hzs'). intros x Hx'. apply MU3. cbn [outside].
        rewrite zs_head_size in Hx'. unfold GZ_OFF_STRM in Hx'. split; [lia| exact I]. }
      rewrite Hfa. rewrite Hfa in Hza.
      refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                m2 m3 ga ga nx ip op st sk ni' ni' no' ti' to' hw eo pa rs ao' q0 q1 r1 r2
                nx st sk no' hw eo pa rs ao' Hfa' Hmema Hza Hdisja Hrnga _ WM3 GH3'' ZP3 Hfa'
                Eaina eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      eapply munch_weaken; [|exact MU3]. intros x Hx'. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx'.
      cbn [outside] in Hx' |- *. destruct Hx' as [Hx' _]. rewrite <- Hfa in Hx'. split; [lia| exact I]. }
    split; [destruct (g_direct ga =? 1); lia|]. split; [|exact (pf_api_read ga Hera Hmga)].
    split; [intros E; discriminate E|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hmga; exact (eq_sym Hmode)|]. split; [exact (same_pos_fd g ga Hposa)|].
    rewrite (same_pos_used g ga Hposa), (proj1 Hposa). lia.
  - (* a read handle past LOOK: [direct] *)
    destruct (Her g eq_refl Hmode) as (Ehow & _). pose proof Hfields as Hf1. destruct Hf1 as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hmode) as (_ & Ehw & _ & _).
    apply pf_model_direct_no; [intros (_ & H & _); exact (Ehow0 H)|].
    eapply evt_mono.
    { eapply gdr_nolook with (A := addr (g_self g)) (have := x_have (g_x g)) (mode := g_mode g) (how := how)
        (nxt := nxt) (pos := x_pos (g_x g)) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g)
        (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (start := start) (eof := eof)
        (past := past) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
        (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | (right; left; rewrite Ehw; exact Ehow0) | (intros _; lia) | lia]. }
    intros ms' (b1 & b2 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hrok].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact Hf0]|].
    split; [destruct (g_direct g =? 1); lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
  - (* a read handle with bytes pending: [direct] *)
    destruct (Her g eq_refl Hmode) as (Ehow & _). pose proof Hfields as Hf1. destruct Hf1 as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hmode) as (_ & Ehw & _ & _).
    apply pf_model_direct_no; [intros (_ & _ & H); exact (Hx H)|].
    eapply evt_mono.
    { eapply gdr_nolook with (A := addr (g_self g)) (have := x_have (g_x g)) (mode := g_mode g) (how := how)
        (nxt := nxt) (pos := x_pos (g_x g)) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g)
        (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (start := start) (eof := eof)
        (past := past) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
        (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | (right; right; exact Hx) | (intros _; lia) | lia]. }
    intros ms' (b1 & b2 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hrok].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact Hf0]|].
    split; [destruct (g_direct g =? 1); lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
  - (* not a read handle: [direct] *)
    apply pf_model_direct_no; [intros (H & _); exact (Hmode H)|].
    pose proof Hfields as Hf1. destruct Hf1 as (_ & _ & _ & _ & _ & _ & _ & _).
    eapply evt_mono.
    { eapply gdr_nolook with (A := addr (g_self g)) (have := x_have (g_x g)) (mode := g_mode g) (how := how)
        (nxt := nxt) (pos := x_pos (g_x g)) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g)
        (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (start := start) (eof := eof)
        (past := past) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
        (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
        first [exact Hhead | (left; exact Hmode) | (intros Hc; exfalso; exact (Hmode Hc)) | lia]. }
    intros ms' (b1 & b2 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [|exact Hrok].
    unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite pa_gzw_wz; reflexivity| exact Hf0]|].
    split; [destruct (g_direct g =? 1); lia|]. split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
Qed.

End Fetch.
