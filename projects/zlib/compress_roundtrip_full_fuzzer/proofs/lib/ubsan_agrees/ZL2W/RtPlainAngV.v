(** * ZL2W.RtPlainAngV (unit-d,           ;           s1). NEW.
    RtPlainAng's EVW, PROVED at the placement invariant [PLA] and       's budget LBUDGET2 = 2^33:
    - [PLA mo]: every map of the model ends at or below the break, or starts at or above FLOOR2 = 2^35; and the
      break's floor (vm_start_brk) is at most 2^33;
    - per event, the answer (RtPlainAngW's witnesses, through RtPlainAngE's paths) and PLA after it.
    Then [EVW3_all], the dispatcher over every event       's ledger allows, and [membedA3P] =
    RtPlainAngC.membedA3 at PL := PLA and a budget B <= LBUDGET2.          (          R6' / R6-iv,           ):
    PLA's third conjunct is mmap_base_min <= vm_mmap_base, and the angelic side brings its own request cap
    (                       / mcapL): a fresh map of at most RCAP3 bytes is placed below lps's search top
    mmap_top = min mb (page_round_down alloc_top) (RtPlainAngG.gap_floor2_top). EVW_all / membedA2 are gone. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Placement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe STree Malloc Prog KInv KStep Relim LB_Logic LB_Kernel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Unforced LB_Embed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.LBC Require Import Unforced2 LB_KCount2 LB_Embed2 LB_Raw2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAng.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.LBC.LB_MapCap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW expanded *)
(* kitfix4 alias stage: Module E := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE expanded *)
Module G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngG.
Module A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAng.
Module LPl := LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.
Module AC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngC.
Module MC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.LBC.LB_MapCap.

Section V.
Context {CE__ : Ceiling}.

(** the placement invariant.          (team-lead R6) gave it a third conjunct;          (team-lead R6' / R6-iv,
              ), lps 7706: that conjunct is mmap_base_min <= vm_mmap_base, which EVERY valid entry meets
    (valid_mmap_base) and the partner too (RtPlainP1.mbP = alloc_ceiling); no step moves vm_mmap_base or vm_init_sp.
    lps's top-down search top mmap_top = min mb (page_round_down alloc_top) is then at or above mmap_base_min
    (mmap_top_lb): the vDSO pair sits just below it, far above the break area, and Linux's answer to a fresh map of
    at most RCAP3 bytes (Spec/LBC/LB_MapCap) is at or above FLOOR2 (RtPlainAngG.gap_floor2_top). *)
Definition PLA (mo : Model) : Prop :=
  (forall a sz, In (a, sz) (vm_maps (m_vmmaps mo)) ->
     bv_unsigned a + bv_unsigned sz <= bv_unsigned (vm_brk (m_vmmaps mo)) \/ FLOOR2 <= bv_unsigned a)
  /\ bv_unsigned (vm_start_brk (m_vmmaps mo)) <= 2 ^ 33
  /\ mmap_base_min <= bv_unsigned (vm_mmap_base (m_vmmaps mo)).

Lemma ceil_lt : alloc_ceiling < 2 ^ 47.
Proof. pose proof alloc_ceiling_le. lia. Qed.

(**          /           the third conjunct is kept by a step that keeps vm_mmap_base (and vm_init_sp) *)
Lemma pla3_vm : forall h h', vm_mmap_base h' = vm_mmap_base h -> vm_init_sp h' = vm_init_sp h ->
  mmap_base_min <= bv_unsigned (vm_mmap_base h) -> mmap_base_min <= bv_unsigned (vm_mmap_base h').
Proof. intros h h' E1 E2 H. rewrite E1. exact H. Qed.

Lemma prd_gt : forall x, x - 4096 < page_round_down_Z x.
Proof.
  intros x. unfold page_round_down_Z, page_size.
  pose proof (Z.div_mod x 4096 ltac:(lia)). pose proof (Z.mod_pos_bound x 4096 ltac:(lia)). lia.
Qed.

(** rounding an aligned value up is the identity *)
Lemma pru_aligned : forall x, x mod 4096 = 0 -> page_round_up_Z x = x.
Proof.
  intros x H. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod x 4096 ltac:(lia)) as D. rewrite H, Z.add_0_r in D.
  replace (x + 4096 - 1) with (4095 + (x / 4096) * 4096) by lia.
  rewrite Z.div_add by lia. replace (4095 / 4096) with 0 by reflexivity. lia.
Qed.

(**          (R6'): mmap_base_min is page aligned and below every ceiling; lps's search top lies between
    mmap_base_min and page_round_down alloc_top once mmap_base_min <= mb and mmap_base_min <= alloc_top *)
Lemma prd_mbmin : page_round_down_Z mmap_base_min = mmap_base_min.
Proof. vm_compute. reflexivity. Qed.

Lemma mbmin_aligned : mmap_base_min mod page_size = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma mbmin_le_ceil : mmap_base_min <= alloc_ceiling.
Proof. pose proof alloc_ceiling_ge as Cg. unfold mmap_base_min. lia. Qed.

Lemma mmap_top_lb : forall h, mmap_base_min <= bv_unsigned (vm_mmap_base h) -> mmap_base_min <= alloc_top h ->
  mmap_base_min <= mmap_top h /\ mmap_top h <= page_round_down_Z (alloc_top h).
Proof.
  intros h H1 H2. unfold mmap_top.
  assert (H3 : mmap_base_min <= page_round_down_Z (alloc_top h))
    by (apply LPl.page_round_down_Z_greatest; [exact H2| exact mbmin_aligned]).
  lia.
Qed.

(**          /          (R6'): at PLA (and KL's alloc_top = alloc_ceiling), the vDSO pair starts at most 22 pages
    below mmap_base_min: it ends at page_round_down mmap_top, and mmap_top is at least mmap_base_min *)
Lemma vdso_far : forall mo e, PLA mo -> alloc_top (m_vmmaps mo) = alloc_ceiling ->
  In e (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) -> mmap_base_min - 22 * 4096 <= elo e.
Proof.
  intros mo [a n] (_ & _ & Hmb) Htop Hin.
  set (h := m_vmmaps mo) in *.
  pose proof mbmin_le_ceil as Mc.
  destruct (mmap_top_lb h Hmb ltac:(rewrite Htop; exact Mc)) as [Mt1 Mt2].
  pose proof (prd_gt (mmap_top h)) as P2.
  pose proof (page_round_down_Z_le (mmap_top h)) as P3. pose proof (page_round_down_Z_le (alloc_top h)) as P4.
  pose proof (vdso_len_bounds (m_kernel mo)) as VL. pose proof (alloc_top_lt h) as AT.
  assert (Hv64 : vdso_top h < two_pow_64) by (unfold vdso_top; lia).
  destruct (vdso_reserved_above (m_kernel mo) (vdso_top h) a n Hv64 Hin) as [H1 _].
  unfold elo; cbn [fst]. unfold vdso_top in H1. unfold page_size in *. lia.
Qed.

(**           every piece munmap leaves (State.maps_subtract) lies inside a map it came from *)
Lemma iv_subtract_sub : forall a sz lo hi a' s', bv_unsigned a + bv_unsigned sz <= 2 ^ 64 ->
  In (a', s') (iv_subtract a sz lo hi) ->
  bv_unsigned a <= bv_unsigned a' /\ bv_unsigned a' + bv_unsigned s' <= bv_unsigned a + bv_unsigned sz.
Proof.
  intros a sz lo hi a' s' Hw Hin. unfold iv_subtract in Hin.
  pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 sz) as Rs.
  unfold bv_modulus in Ra, Rs. cbn in Ra, Rs.
  apply in_app_or in Hin as [Hin|Hin].
  - destruct (bv_unsigned a <? lo) eqn:E1; [| destruct Hin].
    destruct Hin as [Heq|[]]. injection Heq as <- <-. apply Z.ltb_lt in E1.
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. lia.
  - destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:E2; [| destruct Hin].
    destruct Hin as [Heq|[]]. injection Heq as <- <-. apply Z.ltb_lt in E2.
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. lia.
Qed.

Lemma maps_subtract_sub : forall maps lo hi a' s',
  (forall e, In e maps -> ehi e <= 2 ^ 64) -> In (a', s') (maps_subtract maps lo hi) ->
  exists a sz, In (a, sz) maps /\ bv_unsigned a <= bv_unsigned a'
               /\ bv_unsigned a' + bv_unsigned s' <= bv_unsigned a + bv_unsigned sz.
Proof.
  induction maps as [|[a sz] r IH]; intros lo hi a' s' Hw Hin; cbn [maps_subtract] in Hin; [destruct Hin|].
  apply in_app_or in Hin as [Hin|Hin].
  - exists a, sz. split; [left; reflexivity|].
    apply (iv_subtract_sub a sz lo hi a' s'); [| exact Hin].
    exact (Hw (a, sz) (or_introl eq_refl)).
  - destruct (IH lo hi a' s' (fun e He => Hw e (or_intror He)) Hin) as (b & n & Hb & H1 & H2).
    exists b, n. split; [right; exact Hb| split; [exact H1| exact H2]].
Qed.

(** a brk resolution's model: maps, break, floor *)
Lemma vm_maps_brk_next : forall mo req r, vm_maps (m_vmmaps (with_brk_next mo req r)) = brk_maps_next (m_vmmaps mo) req r.
Proof. intros. rewrite m_vmmaps_with_brk_next. reflexivity. Qed.
Lemma vm_brk_brk_next : forall mo req r, vm_brk (m_vmmaps (with_brk_next mo req r)) = r.
Proof. intros. rewrite m_vmmaps_with_brk_next. reflexivity. Qed.
Lemma vm_start_brk_next : forall mo req r, vm_start_brk (m_vmmaps (with_brk_next mo req r)) = vm_start_brk (m_vmmaps mo).
Proof. intros. rewrite m_vmmaps_with_brk_next. reflexivity. Qed.
Lemma vm_mmap_base_brk_next : forall mo req r,
  vm_mmap_base (m_vmmaps (with_brk_next mo req r)) = vm_mmap_base (m_vmmaps mo).
Proof. intros. rewrite m_vmmaps_with_brk_next. reflexivity. Qed.
Lemma vm_init_sp_brk_next : forall mo req r, vm_init_sp (m_vmmaps (with_brk_next mo req r)) = vm_init_sp (m_vmmaps mo).
Proof. intros. rewrite m_vmmaps_with_brk_next. reflexivity. Qed.

(**           a brk resolution keeps PLA's third conjunct *)
Lemma pla3_brk_next : forall mo req r, mmap_base_min <= bv_unsigned (vm_mmap_base (m_vmmaps mo)) ->
  mmap_base_min <= bv_unsigned (vm_mmap_base (m_vmmaps (with_brk_next mo req r))).
Proof.
  intros mo req r H. apply (pla3_vm (m_vmmaps mo)); [apply vm_mmap_base_brk_next| apply vm_init_sp_brk_next| exact H].
Qed.

(** ** brk(0): the model's maps and break do not move *)
Lemma pla_brk0 : forall mo, PLA mo -> PLA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo).
Proof.
  intros mo (Hm & Hs & Hmb). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo.
  split; [| split; [rewrite vm_start_brk_next; exact Hs| exact (pla3_brk_next mo _ _ Hmb)]].
  rewrite vm_maps_brk_next, vm_brk_brk_next. unfold brk_maps_next, brk_grants, brk_is_grow.
  rewrite Z.ltb_irrefl, Bool.andb_false_r. change (w_is0 (Z_to_bv 64 0)) with true. cbn [negb andb app].
  exact Hm.
Qed.

Lemma evw_brk0 : forall s0 mo, PLA mo ->
  exists z s' mo', tpath nstep (ev_step (EBrk 0) s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step (EBrk 0) s0) mo [] (Ok (z, s')) mo' /\ PLA mo'.
Proof.
  intros s0 mo HP. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_brk0 s0 mo) as [H1 H2].
  exists (bv_unsigned (vm_brk (m_vmmaps mo))), (set_brk_ps (bv_unsigned (vm_brk (m_vmmaps mo))) s0), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo).
  split; [exact H1|]. split; [exact H2| apply pla_brk0; exact HP].
Qed.

(** ** a brk grow from a break [cur], to [req]: the conditions, the answer, PLA after *)
Lemma evw_brk_grow : forall s0 mo L req cur,
  KL L (ps_brk s0) mo -> LN2 L mo -> PLA mo ->
  bv_unsigned (vm_brk (m_vmmaps mo)) = cur -> ps_brk s0 = cur -> 0 < cur ->
  cur < req -> req <= cur + 3 * PGSZ -> cur <= 2 ^ 34 ->
  (*         , lps 7706: both ends page aligned (true at both callers in EVW_all: KInv.event_pre's EBrk) *)
  cur mod 4096 = 0 -> req mod 4096 = 0 ->
  vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  exists z s' mo', tpath nstep (ev_step (EBrk req) s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step (EBrk req) s0) mo [] (Ok (z, s')) mo' /\ PLA mo'
                   /\ z = req.
Proof.
  intros s0 mo L req cur HK HN HP Hb Hpb Hc Hlt Hle Hcb Hcal Hral Hlive. pose proof HP as (Hm & Hs & Hmb).
  pose proof (kl_top _ _ _ HK) as Htop. pose proof alloc_ceiling_ge as Cg. pose proof ceil_lt as Cl.
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
  pose proof HN as (_ & HLIM & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_le req) as R1. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_ge req) as R2.
  assert (Hgo : brk_grow_ok mo (Z_to_bv 64 req) (Z_to_bv 64 req) = true).
  { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.brk_grow_ok_of mo req cur Hb); [lia| rewrite Htop; unfold PGSZ in *; lia| rewrite Htop; lia| |].
    - intros a sz Hin. apply in_app_or in Hin as [Hin|Hin].
      + (*         , lps 7706: a reserved range is the image's (below the break floor) or the vDSO pair's, which
           at PLA sits within 22 pages of alloc_ceiling (vdso_far), far above the grown break *)
        destruct (kl_resv_top _ _ _ HK (a, sz) Hin) as [Hr|[HV _]].
        * left. unfold ehi in Hr. cbn [fst snd] in Hr. lia.
        * right. pose proof (vdso_far mo (a, sz) HP Htop HV) as Hf. unfold elo in Hf. cbn [fst] in Hf.
          unfold mmap_base_min in Hf. unfold PGSZ in *. lia.
      + destruct (Hm a sz Hin) as [Hl|Hr]; [left; lia| right; unfold FLOOR2, PGSZ in *; lia].
    - (*         , lps 7706 (RtPlainAngE's A4 premise): the brk charge is page-rounded *)
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_ge cur) as R3.
      pose proof (gk2_budget mo (page_round_up_Z req - page_round_up_Z cur) (minv_clean _ (kl_minv _ _ _ HK))
                    HLIM Hlive) as Hg.
      apply Hg. left. unfold SMALLREQ, PGSZ in *. lia. }
  assert (Hst : nstep (NBrk req) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff mo (Z_to_bv 64 req)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_mo mo (Z_to_bv 64 req)) []).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_nstep; [unfold PGSZ in *; lia| unfold min_brk; lia| lia| exact Hgo]. }
  assert (Hd : dec_brk (ps_brk s0) req (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff mo (Z_to_bv 64 req)) = Some BrkGrown).
  { rewrite Hpb. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.dec_brkg; [lia| unfold PGSZ in *; lia| unfold PGSZ in *; lia| exact Hb]. }
  assert (Er : bv_unsigned (Z_to_bv 64 req) = req) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small; unfold PGSZ in *; lia).
  exists req, (set_brk_ps req s0), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_mo mo (Z_to_bv 64 req)).
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_brkg_path nstep s0 mo req ltac:(lia) Hst Hd)|].
  split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_brkg_path nstep_ok s0 mo req ltac:(lia)); [| exact Hd];
          apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.nstep_ok_mem; [exact I| exact Hst| right; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff eff_ret]; exact Er]|].
  split; [| reflexivity].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_mo. split; [| split; [rewrite vm_start_brk_next; exact Hs| exact (pla3_brk_next mo _ _ Hmb)]].
  rewrite vm_maps_brk_next, vm_brk_brk_next, Er. unfold brk_maps_next. rewrite Hb, Er.
  replace (0 <? cur) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (req <? cur) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
  unfold brk_grants, brk_is_grow. rewrite (w_is0_pos (Z_to_bv 64 req)) by lia. rewrite Hb, Er.
  replace (0 <? cur) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (cur <? req) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb andb].
  (*         , lps 7706: the grant is the page range [page_round_up cur, page_round_up req) (Mmap.brk_grants);
     both ends are page aligned here, so it is [cur, req) *)
  unfold brk_page_range. rewrite (pru_aligned cur Hcal), (pru_aligned req Hral).
  intros a sz Hin. apply in_app_or in Hin as [Hin|Hin].
  - rewrite (proj2 (Z.ltb_lt cur req) ltac:(lia)) in Hin. destruct Hin as [Heq|[]].
    injection Heq as <- <-. left. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. lia.
  - destruct (Hm a sz Hin) as [Hl|Hr]; [left; lia| right; exact Hr].
Qed.

(** ** a fresh map of [len] bytes, read-write or inaccessible, at a gap above FLOOR2 *)
Lemma mmap_len_mod : forall len, mmap_len len mod page_size = 0.
Proof. intros len. unfold mmap_len, page_round_up_Z. apply Z.mod_mul. unfold page_size. lia. Qed.

(**          /          (team-lead R6' / R6-iv), lps 7706: a fresh anonymous map lands where Linux places it
    (Sys/Mm/Mmap.linux_place, RtPlainAngW's LAST premise). lps searches below mmap_top = min mb
    (page_round_down alloc_top), which at PLA is at or above mmap_base_min (mmap_top_lb). RtPlainAngG.gap_floor2_top
    (and, on the THP path, gap_floor2_top_pmd) gives a free gap at or above FLOOR2 below it, for a request of at most
    RCAP3 (Spec/LBC/LB_MapCap, the angelic cap) at a map count below NMAX2; Linux's answer is the HIGHEST fit, or the
    bottom-up fallback from task_unmapped_base, and both are at or above FLOOR2 (thp_align only moves the answer up). *)
Lemma place_fresh : forall s0 mo L len, KL L (ps_brk s0) mo -> LI L mo -> PLA mo -> 0 < len ->
  vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 -> mmap_len len <= MC.RCAP3 ->
  exists g, LMm.linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) g
    /\ g mod page_size = 0 /\ FLOOR2 <= g /\ g + mmap_len len <= alloc_top (m_vmmaps mo)
    /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 (mmap_len len)) = true.
Proof.
  intros s0 mo L len HK HL HP Hlen Hlive Hc Hcap. pose proof HP as (_ & _ & Hmb).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_ge len) as R1.
  assert (Hnz : 0 < mmap_len len) by (unfold mmap_len; lia).
  pose proof (mmap_len_mod len) as Hnal.
  pose proof (kl_top _ _ _ HK) as Htop. pose proof mbmin_le_ceil as Mc.
  destruct (mmap_top_lb (m_vmmaps mo) Hmb ltac:(rewrite Htop; exact Mc)) as [Mt1 Mt2].
  pose proof (page_round_down_Z_le (alloc_top (m_vmmaps mo))) as P4.
  assert (FIT : forall w g, 0 < w -> w mod page_size = 0 -> g mod page_size = 0 -> FLOOR2 <= g ->
            g + w <= mmap_top (m_vmmaps mo) ->
            region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 g) (Z_to_bv 64 w) = true ->
            LMm.gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) page_size (mmap_top (m_vmmaps mo)) w g).
  { intros w g Hw Hwal Hgal HgF Hgt Hfr. unfold LMm.gap_fits.
    split; [exact Hgal|]. split; [unfold page_size, FLOOR2 in *; lia|]. split; [first [exact Hgt| lia]| exact Hfr]. }
  assert (TS : forall w a, (exists g, LMm.gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) page_size
                                        (mmap_top (m_vmmaps mo)) w g /\ FLOOR2 <= g) ->
            LMm.topdown_search (m_vmmaps mo) w a -> FLOOR2 <= a).
  { intros w a (g & Hg & HgF) [[_ Hhi]|[_ [(_ & Hlo & _) _]]].
    - specialize (Hhi g Hg). lia.
    - unfold LMm.task_unmapped_base, FLOOR2 in *. lia. }
  destruct (G.gap_floor2_top L (ps_brk s0) mo (mmap_len len) (mmap_top (m_vmmaps mo)) HK (LI_gk _ _ HL) Hlive Hnz
              Hnal ltac:(rewrite prd_mbmin; exact Mt1) ltac:(lia) Hc Hcap)
    as (g0 & G0al & G0F & G0t & G0fr).
  pose proof (FIT (mmap_len len) g0 Hnz Hnal G0al G0F G0t G0fr) as F0.
  destruct (LPl.linux_place_exists (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) Hnz Hnal
              (ex_intro _ g0 (or_introl F0))) as [a Ha].
  destruct (LPl.linux_place_admissible (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) a
              Hnz Hnal Ha) as (Aal & Apos & Atop & Afr).
  exists a. split; [exact Ha|]. split; [exact Aal|]. split; [| split; [exact Atop| exact Afr]].
  unfold LMm.linux_place in Ha. cbv zeta in Ha.
  replace (LMm.hint_address (Z_to_bv 64 0) =? 0) with true in Ha by (vm_compute; reflexivity).
  cbv iota in Ha.
  destruct (kb_thp (m_kernel mo) && (mmap_len len mod LMm.pmd_size =? 0)) eqn:Ethp.
  - destruct Ha as [(ret & Hret & ->)|[_ Hts]].
    + assert (Hp1 : 0 < mmap_len len + LMm.pmd_size) by (unfold LMm.pmd_size; lia).
      assert (Hp1al : (mmap_len len + LMm.pmd_size) mod page_size = 0).
      { rewrite Zplus_mod, Hnal. vm_compute. reflexivity. }
      destruct (G.gap_floor2_top_pmd L (ps_brk s0) mo (mmap_len len + LMm.pmd_size) (mmap_top (m_vmmaps mo)) HK
                  (LI_gk _ _ HL) Hlive Hp1 Hp1al ltac:(rewrite prd_mbmin; exact Mt1) ltac:(lia) Hc ltac:(lia))
        as (g1 & G1al & G1F & G1t & G1fr).
      pose proof (TS _ ret (ex_intro _ g1 (conj (FIT _ g1 Hp1 Hp1al G1al G1F G1t G1fr) G1F)) Hret) as Hr.
      pose proof (LPl.thp_align_bounds ret) as [Hb1 _]. lia.
    + exact (TS _ a (ex_intro _ g0 (conj F0 G0F)) Hts).
  - exact (TS _ a (ex_intro _ g0 (conj F0 G0F)) Ha).
Qed.

Lemma evw_fresh : forall s0 mo L len prot,
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> PLA mo -> 0 < len -> (prot = PROT_NONE \/ prot = PROT_RW) ->
  vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  (mmap_len len <= SMALLREQ \/ vm_live_bytes (m_vmmaps mo) + mmap_len len <= KLIM2) ->
  kcnt (vm_maps (m_vmmaps mo)) + 1 <= NMAX2 -> mmap_len len <= MC.RCAP3 ->
  exists z s' mo', tpath nstep (ev_step (EMmap 0 len prot MAPF) s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step (EMmap 0 len prot MAPF) s0) mo [] (Ok (z, s')) mo' /\ PLA mo'.
Proof.
  intros s0 mo L len prot HK HL HN HP Hlen Hprot Hlive Hreq Hc Hcap. pose proof HP as (Hm & Hs & Hmb).
  pose proof (kl_top _ _ _ HK) as Htop. pose proof alloc_ceiling_ge as Cg. pose proof ceil_lt as Cl.
  pose proof HN as (_ & HLIM & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_ge len) as R1.
  assert (R1' : len <= mmap_len len) by (unfold mmap_len; exact R1).
  assert (Hml : mmap_len len <= 2 ^ 33).
  { destruct Hreq as [H|H]; [unfold SMALLREQ in H; lia|].
    pose proof (live_bytes_nonneg (vm_maps (m_vmmaps mo))). unfold vm_live_bytes in *. unfold KLIM2 in H. lia. }
  assert (Hnz : 0 < mmap_len len) by (unfold mmap_len; lia).
  destruct (place_fresh s0 mo L len HK HL HP Hlen Hlive Hc Hcap) as (g & Hpl & Hgal & HgF & Hgtop & Hgfree).
  rewrite Htop in Hgtop.
  assert (Eg : bv_unsigned (Z_to_bv 64 g) = g) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small; unfold FLOOR2 in *; lia).
  assert (PL' : forall mo', vm_maps (m_vmmaps mo') = (Z_to_bv 64 g, Z_to_bv 64 (mmap_len len)) :: vm_maps (m_vmmaps mo) ->
                  vm_brk (m_vmmaps mo') = vm_brk (m_vmmaps mo) ->
                  vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo) ->
                  vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo) ->
                  vm_init_sp (m_vmmaps mo') = vm_init_sp (m_vmmaps mo) -> PLA mo').
  { intros mo' E1 E2 E3 E4 E5. split; [| split; [rewrite E3; exact Hs| exact (pla3_vm _ _ E4 E5 Hmb)]].
    rewrite E1, E2.
    intros a sz [Heq|Hin]; [injection Heq as <- <-; right; rewrite Eg; exact HgF| exact (Hm a sz Hin)]. }
  destruct Hprot as [-> | ->].
  - assert (Hst : nstep (NMmap 0 len PROT_NONE MAPF) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapn_eff g (mmap_len len)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapn_mo mo g (mmap_len len)) []).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_none_nstep; [unfold FLOOR2 in *; lia| exact Hgal| unfold FLOOR2 in *; lia| rewrite Htop; lia|
                                 rewrite Htop; lia| exact Hgfree| exact Hpl]. }
    exists g, s0, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapn_mo mo g (mmap_len len)).
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_mmap_none_path nstep s0 mo len g _ Hst Hgal ltac:(unfold FLOOR2 in *; lia) Hgtop)|].
    split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_mmap_none_path nstep_ok s0 mo len g _); [| exact Hgal| unfold FLOOR2 in *; lia| exact Hgtop];
            apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.nstep_ok_mem; [exact I| exact Hst|]; cbn [mem_granted OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapn_eff eff_ret];
            apply errno_of_lit; unfold FLOOR2 in *; lia|].
    apply PL'; reflexivity.
  - assert (Hbud : vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo)).
    { apply gk2_budget; [exact (minv_clean _ (kl_minv _ _ _ HK))| exact HLIM| exact Hlive| exact Hreq]. }
    assert (Hst : nstep (NMmap 0 len PROT_RW MAPF) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_eff g (mmap_len len)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_mo mo g (mmap_len len)) []).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_rw_nstep; [unfold FLOOR2 in *; lia| exact Hgal| unfold FLOOR2 in *; lia| rewrite Htop; lia|
                               rewrite Htop; lia| exact Hgfree| exact Hbud| exact Hpl]. }
    exists g, s0, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_mo mo g (mmap_len len)).
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_mmap_rw_path nstep s0 mo len g _ Hst Hgal ltac:(unfold FLOOR2 in *; lia) Hgtop)|].
    split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_mmap_rw_path nstep_ok s0 mo len g _); [| exact Hgal| unfold FLOOR2 in *; lia| exact Hgtop];
            apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.nstep_ok_mem; [exact I| exact Hst|]; cbn [mem_granted OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_eff eff_ret];
            apply errno_of_lit; unfold FLOOR2 in *; lia|].
    apply PL'; reflexivity.
Qed.

(** ** rounding an aligned value up is the identity (          moved above evw_brk_grow, its new user) *)

Lemma mmap_len_idem : forall l, mmap_len (round_up_pg l) = mmap_len l.
Proof.
  intros l. unfold mmap_len. rewrite round_up_pg_eq. apply pru_aligned.
  pose proof (mmap_len_mod l) as H. unfold mmap_len, page_size in H. exact H.
Qed.

(** a map that contains a range: the boolean *)
Lemma map_contains_of : forall maps e lo n, In e maps -> 0 <= lo < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
  bv_unsigned (fst e) <= lo -> lo + n <= bv_unsigned (fst e) + bv_unsigned (snd e) ->
  map_contains maps (Z_to_bv 64 lo) (Z_to_bv 64 n) = true.
Proof.
  intros maps e lo n Hin Hl Hn H1 H2. unfold map_contains. apply existsb_exists. exists e. split; [exact Hin|].
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma m_vmmaps_with_vmmaps_eq : forall h mo, m_vmmaps (with_vmmaps h mo) = h.
Proof. reflexivity. Qed.

(** ** musl's guard page at the break's floor *)
Lemma evw_guard : forall s0 mo L cur, KL L (ps_brk s0) mo -> PLA mo -> ld_brk L = BPGuard cur ->
  exists z s' mo', tpath nstep (ev_step (EMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step (EMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) s0) mo [] (Ok (z, s')) mo'
                   /\ PLA mo'.
Proof.
  intros s0 mo L cur HK [Hm [Hs Hmb]] Hph.
  pose proof (kl_top _ _ _ HK) as Htop. pose proof alloc_ceiling_ge as Cg. pose proof ceil_lt as Cl.
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
  pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P.
  destruct P as (Ecur & Ebrk & Epb & Hreg & Hcl & (e & Hin & He1 & He2) & _).
  set (A := round_up_pg cur).
  assert (EA : A = cur) by (unfold A; rewrite round_up_pg_eq; apply pru_aligned; rewrite Ecur; exact S2).
  assert (Hfree : region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true).
  { (*         , lps 7706 (KInv.resv_top): a reserved range ends at or below the break floor, or is the vDSO pair's,
       at least 4 pages above it *)
    apply region_free_intro. intros a sz Hr.
    destruct (kl_resv_top _ _ _ HK (a, sz) Hr) as [R|[_ R]];
      unfold ehi, elo in R; cbn [fst snd] in R; unfold iv_overlap;
      repeat rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by (unfold PGSZ in *; lia);
      apply andb_false_iff; [left| right]; apply Z.ltb_ge; unfold PGSZ in *; lia. }
  assert (Hcont : map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true).
  { apply (map_contains_of _ e); [exact Hin| unfold PGSZ in *; lia| lia| unfold elo in He1; lia|
                                   unfold ehi in He2; unfold PGSZ in *; lia]. }
  assert (Hst : nstep (NMmap A PGSZ PROT_NONE MAPFX) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_eff A) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_mo mo A) []).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_nstep; [rewrite EA, Ecur; exact S2| lia| rewrite Htop; unfold PGSZ in *; lia|
                         rewrite Htop; lia| exact Hfree| exact Hcont]. }
  exists A, s0, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_mo mo A).
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_guard_path nstep s0 mo A _ Hst ltac:(unfold PGSZ in *; lia))|].
  split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_guard_path nstep_ok s0 mo A _); [| unfold PGSZ in *; lia];
          apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.nstep_ok_mem; [exact I| exact Hst|]; cbn [mem_granted OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_eff eff_ret];
          apply errno_of_lit; unfold PGSZ in *; lia|].
  unfold PLA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_mo, with_mmap_replacement.
  rewrite m_vmmaps_with_mmap_backing_plain by (vm_compute; reflexivity).
  rewrite m_vmmaps_vm_forget_range, m_vmmaps_with_vmmaps_eq. split; [exact Hm| split; [exact Hs| exact Hmb]].
Qed.

(** ** munmap of a group the ledger holds *)
Lemma evw_munmap : forall s0 mo L a len l, KL L (ps_brk s0) mo -> PLA mo -> In (a, l) (ld_groups L) ->
  (len = l \/ len = round_up_pg l) ->
  exists z s' mo', tpath nstep (ev_step (EMunmap a len) s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step (EMunmap a len) s0) mo [] (Ok (z, s')) mo' /\ PLA mo'.
Proof.
  intros s0 mo L a len l HK [Hm [Hs Hmb]] Hin Hlen.
  pose proof alloc_ceiling_ge as Cg. pose proof ceil_lt as Cl. pose proof alloc_ceiling_le as Cle.
  pose proof (kl_groups _ _ _ HK a l Hin) as (G1 & G2 & G3 & G4 & G5 & _).
  assert (Eml : mmap_len len = mmap_len l) by (destruct Hlen as [->| ->]; [reflexivity| apply mmap_len_idem]).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_ge l) as R1. assert (R1' : l <= mmap_len l) by (unfold mmap_len; exact R1).
  assert (Hlen' : 0 < len <= mmap_len l).
  { destruct Hlen as [->| ->]; [lia|]. rewrite round_up_pg_eq. fold (mmap_len l). lia. }
  assert (Hhas : map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (mmap_len len)) = true).
  { unfold map_has. apply existsb_exists. exists (went a (mmap_len l)). split; [exact G5|].
    unfold went, wz. cbn [fst snd]. rewrite Eml.
    rewrite (proj2 (bv_eqb_eq (Z_to_bv 64 a) (Z_to_bv 64 a)) eq_refl).
    rewrite (proj2 (bv_eqb_eq (Z_to_bv 64 (mmap_len l)) (Z_to_bv 64 (mmap_len l))) eq_refl). reflexivity. }
  assert (Hst : nstep (NMunmap a len) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_eff a (mmap_len len)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_mo mo a (mmap_len len)) []).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_nstep; [unfold page_size, PGSZ in *; lia| lia| lia| rewrite Eml; unfold TASK_SIZE; lia| exact Hhas]. }
  exists 0, s0, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_mo mo a (mmap_len len)).
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_munmap_path nstep s0 mo a len _ Hst)|].
  split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_munmap_path nstep_ok s0 mo a len _);
          apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.nstep_ok_mem; [exact I| exact Hst| cbn [mem_granted]; reflexivity]|].
  (*         , lps 7706 (RtPlainAngW G3: munm_mo is the model's maps_subtract over vm_maps): every piece left lies
     inside a map it came from (maps_subtract_sub), so it still ends at or below the break or starts at or above
     FLOOR2 *)
  unfold PLA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_mo. rewrite m_vmmaps_with_mmap_destroyed. unfold LMm.mmap_fixed_destroyed_next.
  split; [| split; [exact Hs| exact Hmb]]. cbn [vm_maps vm_brk].
  intros a' sz Hin'.
  pose proof (kl_wf _ _ _ HK) as [Hwf _].
  destruct (maps_subtract_sub _ _ _ a' sz (fun e He => proj2 (Hwf e He)) Hin') as (b0 & n0 & Hb0 & L1 & L2).
  destruct (Hm b0 n0 Hb0) as [Hl|Hr]; [left; lia| right; lia].
Qed.

(** ** mprotect read-write of the next page of a meta area *)
Lemma evw_mprotect : forall s0 mo L b l k, KL L (ps_brk s0) mo -> LN2 L mo -> PLA mo ->
  In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l -> vm_live_bytes (m_vmmaps mo) <= KLIM2 ->
  exists z s' mo', tpath nstep (ev_step (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) s0) mo [] (Ok (z, s')) mo'
                   /\ PLA mo'.
Proof.
  intros s0 mo L b l k HK HN [Hm [Hs Hmb]] Hin Hk Hlive.
  pose proof alloc_ceiling_ge as Cg. pose proof ceil_lt as Cl.
  pose proof HN as (_ & HLIM & _).
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _ & A9).
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) in Hk.
  assert (Hml0 : 0 <= mmap_len l) by (unfold PGSZ in *; lia).
  set (A := b + (1 + k) * PGSZ).
  destruct (A9 (1 + k) ltac:(lia) ltac:(lia)) as (e & Hne & He1 & He2).
  assert (Hna : map_contains (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true).
  { apply (map_contains_of _ e); [exact Hne| unfold A, PGSZ in *; lia| lia| unfold elo, A in *; lia|
                                   unfold ehi, A, PGSZ in *; lia]. }
  assert (Hmc : map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 A) (Z_to_bv 64 4096) = true).
  { apply (map_contains_of _ (went b (mmap_len l))); [exact A7| unfold A, PGSZ in *; lia| lia|
      unfold went, wz; cbn [fst]; rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia; unfold A, PGSZ in *; lia|
      unfold went, wz; cbn [fst snd]; rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia; unfold A, PGSZ in *; lia]. }
  assert (Hbud : mprotect_budget_ok mo (Z_to_bv 64 A) (Z_to_bv 64 4096) = true).
  { apply gk2_mprotect_budget; [exact (minv_clean _ (kl_minv _ _ _ HK))| exact HLIM| exact Hlive]. }
  (*         , lps 7706 (RtPlainAngW G3's premise): the page misses the vDSO pair, which is reserved
     (KInv.kl_vdso_in) and so misses the whole meta map (KInv.kl_went_resv) *)
  assert (Hvd : region_free (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (Z_to_bv 64 A) (Z_to_bv 64 4096)
                = true).
  { apply region_free_intro. intros a sz Hv.
    pose proof (kl_vdso_in _ _ _ HK (a, sz) Hv) as Hr.
    pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 sz) as Rs.
    unfold bv_modulus in Ra, Rs. cbn in Ra, Rs.
    unfold iv_overlap. repeat rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by (unfold A, PGSZ in *; lia).
    destruct (kl_went_resv _ _ _ HK (a, sz) b l Hr (or_intror (ex_intro _ k Hin))) as [H1|H1];
      unfold elo, ehi in H1; cbn [fst snd] in H1; apply andb_false_iff;
      [right| left]; apply Z.ltb_ge; unfold A, PGSZ in *; lia. }
  assert (Hst : nstep (NMprotect A PGSZ PROT_RW) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mprw_eff A)
                  (mprotect_model_next mo (Z_to_bv 64 A) (Z_to_bv 64 4096)) []).
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mprw_nstep; [unfold A, page_size, PGSZ in *; rewrite Z.mod_add; [exact A3| lia]|
                         unfold A, PGSZ in *; lia| exact Hna| exact Hmc| exact Hbud| exact Hvd]. }
  exists 0, s0, (mprotect_model_next mo (Z_to_bv 64 A) (Z_to_bv 64 4096)).
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_mprotect_path nstep s0 mo A _ Hst)|].
  split; [apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.ev_mprotect_path nstep_ok s0 mo A _);
          apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.nstep_ok_mem; [exact I| exact Hst| cbn [mem_granted OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mprw_eff eff_ret]; reflexivity]|].
  unfold PLA, mprotect_model_next. rewrite m_vmmaps_with_vmmaps_eq. split; [exact Hm| split; [exact Hs| exact Hmb]].
Qed.

(** ** the ledger's budget at a growing brk, from BOUND0 at the REFUSAL answer (the break kept) *)
Lemma gm_set_brkph : forall v L, gm (set_brkph v L) = gm L.
Proof. reflexivity. Qed.

Lemma BB_dead_eq : forall L, (forall c, ld_brk L <> BPGuard c) -> BB (set_brkph BPDead L) = BB L.
Proof.
  intros L H. unfold BB. cbn [set_brkph ld_brk ld_brkreg].
  destruct (ld_brk L) as [| c | c | |]; try reflexivity. exfalso. exact (H c eq_refl).
Qed.

Lemma brk_refuse_bound : forall L req cur B, req <> 0 -> cur <> req -> (forall c, ld_brk L <> BPGuard c) ->
  answer_ok L (EBrk req) cur = true -> BOUND0 L (EBrk req) B -> gm L + BB L <= B.
Proof.
  intros L req cur B NZ Hne HG Ha HB. specialize (HB cur Ha).
  assert (Ep : event_post L (EBrk req) cur = set_brkph BPDead L).
  { unfold event_post. rewrite (proj2 (Z.eqb_neq req 0) NZ), (proj2 (Z.eqb_neq cur req) Hne). reflexivity. }
  rewrite Ep, gm_set_brkph, (BB_dead_eq L HG) in HB. exact HB.
Qed.

(** ** THE DISPATCHER (        , R6-iv): RtPlainAngC's EVW3 at PL := PLA (the ledger unused) and a budget
    B <= LBUDGET2 (BOUND is monotone in the budget, RtPlainAngC.BOUND_mono: every case runs at LBUDGET2); a fresh
    map's place comes from the angelic cap QC3 (Spec/LBC/LB_MapCap) *)
Theorem EVW3_all : forall B L e s0 mo, B <= LBUDGET2 -> event_pre L e -> BOUND L e B -> QB2 L e -> MC.QC3 L e ->
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> PLA mo ->
  exists z s' mo', tpath nstep (ev_step e s0) mo [] (Ok (z, s')) mo'
                   /\ tpath nstep_ok (ev_step e s0) mo [] (Ok (z, s')) mo'
                   /\ (answer_ok L e z = true -> PLA mo').
Proof.
  intros B L e s0 mo HBle Hpre HB0 HQ HC3 HK HL HN HP.
  pose proof (AC.BOUND_mono L e B LBUDGET2 HBle HB0) as HB. clear HB0.
  pose proof (LI_elim _ _ HL) as HLv.
  assert (LV0 : 0 <= vm_live_bytes (m_vmmaps mo)) by (unfold vm_live_bytes; apply live_bytes_nonneg).
  pose proof (gm_nonneg L (ps_brk s0) mo HK) as G0.
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4).
  pose proof HP as (_ & Hs & _).
  destruct e as [req|a len prot flags|a len|a len prot|? ? ?|?]; cbn [event_pre] in Hpre; try contradiction.
  - destruct Hpre as [[-> Hph]|[(cur & Hph & Ereq)|(b & l & Hph & Hreg & Ereq)]].
    + destruct (evw_brk0 s0 mo HP) as (z & s' & mo' & H1 & H2 & H3).
      exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
    + pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P. destruct P as (Ecur & Ebrk & Epb & Hreg).
      pose proof (round_up_pg_ge cur) as R1. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngE.pru_le cur) as R2. pose proof (round_up_pg_eq cur) as R3.
      assert (NZ : req <> 0) by (unfold PGSZ in *; lia).
      assert (Hne : cur <> req) by (unfold PGSZ in *; lia).
      assert (Ea : answer_ok L (EBrk req) cur = true).
      { unfold answer_ok. rewrite (proj2 (Z.eqb_neq req 0) NZ), Hph. cbn iota beta zeta. unfold brk_answer_ok.
        rewrite (proj2 (Z.eqb_neq cur req) Hne), Z.eqb_refl. reflexivity. }
      assert (Hg : forall c, ld_brk L <> BPGuard c) by (intros c; rewrite Hph; discriminate).
      pose proof (brk_refuse_bound L req cur LBUDGET2 NZ Hne Hg Ea (proj1 HB)) as HBd.
      assert (Cal : cur mod 4096 = 0) by (rewrite Ecur; unfold PGSZ in S2; exact S2).
      assert (Ral : req mod 4096 = 0).
      { rewrite Ereq, R3, (pru_aligned cur Cal). unfold PGSZ. rewrite Z.mod_add by lia. exact Cal. }
      destruct (evw_brk_grow s0 mo L req cur HK HN HP Ebrk Epb ltac:(lia) ltac:(unfold PGSZ in *; lia)
                  ltac:(unfold PGSZ in *; lia) ltac:(lia) Cal Ral ltac:(unfold LBUDGET2 in HBd; lia))
        as (z & s' & mo' & H1 & H2 & H3 & _).
      exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
    + pose proof (kl_phase _ _ _ HK) as P. rewrite Hph in P. destruct P as (b' & l' & Ereg' & Ebrk & Epb).
      rewrite Hreg in Ereg'. injection Ereg' as <- <-.
      pose proof (kl_brkreg _ _ _ HK b l Hreg) as (R1 & R2 & R3 & R4 & R5 & _).
      pose proof HN as (_ & _ & HN3). specialize (HN3 b l Hreg).
      assert (NZ : req <> 0) by (unfold PGSZ in *; lia).
      assert (Hne : b + l <> req) by (unfold PGSZ in *; lia).
      assert (Ea : answer_ok L (EBrk req) (b + l) = true).
      { unfold answer_ok. rewrite (proj2 (Z.eqb_neq req 0) NZ), Hph, Hreg. cbn iota beta zeta. unfold brk_answer_ok.
        rewrite (proj2 (Z.eqb_neq (b + l) req) Hne), Z.eqb_refl. reflexivity. }
      assert (Hg : forall c, ld_brk L <> BPGuard c) by (intros c; rewrite Hph; discriminate).
      pose proof (brk_refuse_bound L req (b + l) LBUDGET2 NZ Hne Hg Ea (proj1 HB)) as HBd.
      assert (EBB : BB L = l) by (unfold BB; rewrite Hph, Hreg; reflexivity).
      assert (Cal : (b + l) mod 4096 = 0).
      { unfold PGSZ in R2, R4. rewrite Zplus_mod, R2, R4. reflexivity. }
      assert (Ral : req mod 4096 = 0).
      { rewrite Ereq. unfold PGSZ. replace (b + l + 4096) with (b + l + 1 * 4096) by lia.
        rewrite Z.mod_add by lia. exact Cal. }
      destruct (evw_brk_grow s0 mo L req (b + l) HK HN HP Ebrk Epb ltac:(lia) ltac:(unfold PGSZ in *; lia)
                  ltac:(unfold PGSZ in *; lia) ltac:(unfold LBUDGET2, KLIM2 in *; lia) Cal Ral
                  ltac:(unfold LBUDGET2 in HBd; lia))
        as (z & s' & mo' & H1 & H2 & H3 & _).
      exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
  - destruct Hpre as [(Hq & -> & -> & Hprot & Hlen)|(cur & Hph & -> & -> & -> & ->)].
    + pose proof (BOUND0_now_mmap0 L len prot LBUDGET2 (proj1 HB)) as H0.
      pose proof (proj2 HB) as HR. cbn [REQ] in HR. change (Z.land MAPF MAP_FIXED =? 0) with true in HR.
      cbn iota in HR.
      cbn [MC.QC3] in HC3. specialize (HC3 eq_refl). destruct HC3 as [Hc3 Hcap]. pose proof HN as (C & _ & _).
      destruct (evw_fresh s0 mo L len prot HK HL HN HP ltac:(lia) Hprot ltac:(unfold LBUDGET2 in H0; lia)
                  ltac:(destruct HR as [HR|HR]; [left; exact HR| right; unfold LBUDGET2 in HR; lia])
                  ltac:(lia) Hcap)
        as (z & s' & mo' & H1 & H2 & H3).
      exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
    + destruct (evw_guard s0 mo L cur HK HP Hph) as (z & s' & mo' & H1 & H2 & H3).
      exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
  - destruct Hpre as (_ & l & Hin & Hlen).
    destruct (evw_munmap s0 mo L a len l HK HP Hin Hlen) as (z & s' & mo' & H1 & H2 & H3).
    exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
  - destruct Hpre as (_ & -> & -> & b & l & k & Hin & -> & Hk).
    pose proof (BOUND0_now_mprotect L _ _ _ LBUDGET2 (proj1 HB)) as H0.
    destruct (evw_mprotect s0 mo L b l k HK HN HP Hin Hk ltac:(unfold LBUDGET2 in H0; lia))
      as (z & s' & mo' & H1 & H2 & H3).
    exists z, s', mo'. split; [exact H1|]. split; [exact H2|]. intros _. exact H3.
Qed.

(** ** membedA3 at the instance (        , R6-iv): SOME granted path of mallocng's embedded tree, PLA kept, at a
    budget B <= LBUDGET2 with the angelic cap mcapL (Spec/LBC/LB_MapCapRaw.raw_malloc_cap gives both at a malloc) *)
Corollary membedA3P {R} (t : stree ev Z R) (Post : mled -> R -> Prop) (G : PState -> Model -> Prop) B L s0 mo :
  B <= LBUDGET2 -> frame_ok G -> qtree2 B L t Post -> MC.mcapL L t ->
  KL L (ps_brk s0) mo -> LI L mo -> LN2 L mo -> G s0 mo -> PLA mo ->
  exists r s mo', tpath nstep (membed t s0) mo [] (Ok (r, s)) mo'
    /\ tpath nstep_ok (membed t s0) mo [] (Ok (r, s)) mo'
    /\ exists L', cpath L t L' r /\ Post L' r /\ KL L' (ps_brk s) mo' /\ LI L' mo' /\ LN2 L' mo' /\ G s mo'
                  /\ PLA mo' /\ ps_m s = ps_m s0 /\ ps_fa s = ps_fa s0 /\ ps_so s = ps_so s0.
Proof.
  intros HBle HG Hq Hc HK HL HN HGs HP.
  exact (AC.membedA3 B (fun _ mo => PLA mo) (fun L e s0 mo => EVW3_all B L e s0 mo HBle) t Post G L s0 mo
           ltac:(unfold LBUDGET2 in *; lia) HG Hq Hc HK HL HN HGs HP).
Qed.

End V.
