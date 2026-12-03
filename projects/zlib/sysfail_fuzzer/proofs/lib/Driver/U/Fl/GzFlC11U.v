(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzErrorRun GzFlushM GzCloseCalleeS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS ZliftSKitP GzKeepSeqP GzBmapLawsInstP GzOpenS GzFlushPS5 GzFlushPS5K GzFlushPS GzSeekPS
  GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS GzFlushSU5 GzFlushSU5K GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC0bU GzZrC1U GzZrC1bU GzZrC9hU GzZrC9aU GzZrC9cU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Fl Require GzFlAU GzFlC8U GzFlC9cU GzFlushW1U GzFlushW2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorNullU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation RFREE_STACK_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK.
#[local] Notation QF := (GzFlushPS5.gzflush_post PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
                          GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                          GzCallConcU.gzc_rauxv_okU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
#[local] Notation QK := (GzFlushPS5K.gzflush_postK PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
                          GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                          GzCallConcU.gzc_rauxv_okU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
#[local] Notation RAE := (Z_to_bv 64 (AddrUS.f_gzflush + 92)).
#[local] Notation RAZ := (Z_to_bv 64 (AddrUS.f_gzflush + 124)).
#[local] Notation RAC := (Z_to_bv 64 (AddrUS.f_gzflush + 148)).

 
Lemma rae_even : bv_unsigned RAE mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma raz_even : bv_unsigned RAZ mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma rac_even : bv_unsigned RAC mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma rae_ret : ret_pc RAE = RAE.
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma raz_ret : ret_pc RAZ = RAZ.
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma rac_ret : ret_pc RAC = RAC.
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.

Lemma signed_lit : forall x, -2^63 <= x < 2^63 -> bv_signed (Z_to_bv 64 x) = x.
Proof.
  intros x H. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap.
  assert (E1 : bv_half_modulus 64 = 2^63) by reflexivity.
  assert (E2 : bv_modulus 64 = 2^64) by reflexivity.
  rewrite E1, E2. rewrite Z.mod_small by lia. lia.
Qed.

Lemma word_of_signed : forall (a : word) x, bv_signed a = x -> a = Z_to_bv 64 x.
Proof.
  intros a x <-. rewrite zb_signed.
  assert (U : bv_unsigned a = bv_unsigned a mod 2^64).
  { rewrite <- unsigned_lit_wrap. f_equal. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (R : 0 <= bv_unsigned a < 2^64) by (rewrite U; apply Z.mod_pos_bound; lia).
  apply bv_eq. rewrite unsigned_lit_wrap.
  destruct (bv_unsigned a <? 2^63).
  - rewrite Z.mod_small by lia. reflexivity.
  - replace (bv_unsigned a - 2^64) with (bv_unsigned a + (-1) * 2^64) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma ranges_fl : forall g, gz_ranges g ->
  -2^31 <= gz_mode g < 2^31 /\ -2^31 <= gz_err g < 2^31 /\ -2^31 <= gz_again g < 2^31 /\ -2^63 <= gz_skip g < 2^63.
Proof.
  intros g H. unfold gz_ranges, gz_s32, gz_s64, gz_u32 in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; lia.
Qed.

 
Lemma wok_gpat0 : forall g a, gz_wok g -> gz_next_in g = GpAt a -> 0 < gz_avail_in g -> False.
Proof.
  intros g a W E H.
  destruct (Z.eq_dec (gz_size g) 0) as [S0|S0].
  - unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & W9 & _).
    destruct (W9 S0) as (_ & _ & _ & A0). lia.
  - unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    specialize (W10 S0). decompose [and or ex] W10; try lia; congruence.
Qed.

 
Lemma fl_granted_ge : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

 
Lemma fl_kept_fresh : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (fl_granted_ge es t [] own b Ht Hb EV H).
Qed.

 
 
Lemma msg_free_runLd : forall g own, (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runLd (fun _ => 0) 0 ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) own (fun _ _ => True).
Proof.
  intros g own HA P.
  assert (H : GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) own
                (fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept)).
  { unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    - cbn [GzErrorRun.msgblk app] in PM. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    - destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      + apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      + cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g))
          by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunFacts.gz_runL_free.
        * eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        * pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3.
          rewrite N.eqb_refl in P3. apply Permutation_sym. exact P3. }
  intros gh SW. destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & SW' & _).
  exists a, gh', es.
  exact (conj E (conj L (conj S (conj C (conj EV (conj T (conj K (conj Q (conj Pk (conj SW' I)))))))))).
Qed.

 
Lemma zero_runLd : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  GzRunFacts.gz_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
    (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g r kept /\ (fst r = 0 \/ fst r = -1)).
Proof.
  intros g W S gh SW.
  destruct (GzCompRunPf.gz_zero_run_fine g W S gh SW) as (a & gh' & es & E & L & Sc & C & EV & T & K & Q & Pk & SW' & R0).
  exists a, gh', es.
  refine (conj E (conj L (conj Sc (conj C (conj EV (conj T (conj K (conj Q (conj Pk (conj SW' (conj R0 _))))))))))).
  destruct a as [r g']. exact (GzFlC8U.zero_m_res g gh r g' gh' E).
Qed.

Lemma n_zero_le : forall r : Z * gzst, (if gz_size (snd r) =? 0 then 7 else 8) <= 8.
Proof. intros r. destruct (gz_size (snd r) =? 0); lia. Qed.

 
Definition KC (rg : Z * gzst * list Z) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(_, g3, _) := rg in ZIface.sret (gz_err g3, g3).

Lemma KC_lfr : forall a, GzRunFacts.gz_lfr ZHooksD.G0 (KC a).
Proof. intros [[r g3] e]. unfold KC. apply GzRunFacts.gz_lfr_ret. Qed.

Lemma KC_run : forall (a : Z * gzst * list Z) gh, exists b gh2, KC a HK gh = Prog.MRet (b, gh2)
  /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof. intros [[r g3] e] gh. eexists _, gh. split; [reflexivity| split; reflexivity]. Qed.

 
Lemma comp_tail_eq : forall g2 flush gh a gh',
  gz_comp_x HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 [] flush gh = Prog.MRet (a, gh') ->
  ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 flush)
    (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)) gh
  = ZIface.sbind (gz_comp_x HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 [] flush) (fun rg => KC rg HK) gh.
Proof.
  intros g2 flush gh a gh' E. unfold gz_comp_m, ZIface.sbind. rewrite E. cbn [Prog.mbind].
  destruct a as [[r g3] e]. reflexivity.
Qed.

 
Definition KZ (flush : Z) (p : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(r, g2) := p in
  if r =? -1 then ZIface.sret (gz_err g2, g2)
  else ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 flush) (fun p3 =>
         let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)).

Lemma KZ_lfr : forall flush a, GzRunFacts.gz_lfr ZHooksD.G0 (KZ flush a).
Proof.
  intros flush [r g2]. unfold KZ.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
  apply GzRunFacts.gz_lfr_bind.
  - exact (proj1 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g2 flush 0 [] 0))).
  - intros [r3 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma KZ_run : forall flush (a : Z * gzst) gh, 0 <= flush <= 5 -> GzWriteRun.gz_wokw (snd a) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, KZ flush a HK gh = Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh
                /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros flush [r g2] gh HF W SW. cbn [snd] in W. unfold KZ.
  destruct (r =? -1).
  - eexists _, gh. split; [reflexivity| split; reflexivity].
  - destruct (GzCompRunPf.gz_comp_run_L g2 flush W HF gh SW) as ([r3 g3] & gh3 & es3 & E3 & _ & S3 & C3 & _).
    exists (gz_err g3, g3), gh3. unfold ZIface.sbind. rewrite E3. cbn [Prog.mbind].
    split; [reflexivity| split; assumption].
Qed.

 
Lemma K1_skip0 : forall g1 flush gh, ((flush <? 0) || (ZW_FINISH <? flush)) = false -> (gz_skip g1 =? 0) = true ->
  GzFlC8U.K1 g1 flush HK gh
  = ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g1 flush)
      (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)) gh.
Proof. intros g1 flush gh F S. unfold GzFlC8U.K1. rewrite F, S. reflexivity. Qed.

 
Lemma K1_zero : forall g1 flush gh, ((flush <? 0) || (ZW_FINISH <? flush)) = false -> (gz_skip g1 =? 0) = false ->
  GzFlC8U.K1 g1 flush HK gh
  = ZIface.sbind (gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g1) (fun a => KZ flush a HK) gh.
Proof. intros g1 flush gh F S. unfold GzFlC8U.K1. rewrite F, S. reflexivity. Qed.

 
Section FlushStepsU.
  Context {rc : runConstT}.
  Variables (Df Dc Tc Dz Tz DE : Z).
  Hypothesis HCOMP : GzZrC0U.zcomp_at Dc Tc.
  Hypothesis HZERO : GzZrC0bU.zzero_at5 Dz Tz.
  Hypothesis HDf : 32 <= Df.
  Hypothesis HDc0 : 0 <= Dc.
  Hypothesis HDc : Dc + 32 <= Df.
  Hypothesis HTc0 : 0 <= Tc.
  Hypothesis HTc : 8 + Tc <= 16.
  Hypothesis HDz0 : 0 <= Dz.
  Hypothesis HDz : Dz + 32 <= Df.
  Hypothesis HTz0 : 0 <= Tz.
  Hypothesis HTz : Tz <= 16.
  Hypothesis HDE0 : 0 <= DE.
  Hypothesis HDE : 48 + RFREE_STACK_U <= DE.
  Hypothesis HDE2 : DE + 32 <= Df.

  Lemma fl_sys_wf_pre : forall D T m st (d : DS) LB LBL ra sp tp fc lo B, GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _]. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre, sys_cells in SY.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    assumption.
  Qed.

  Lemma pre0F : forall Tf m0 st0 d0 LB LBL0 ra sp tp fc0 lo B, GzZrC0U.ZCPRE Df Tf m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
    ATOP <= lo /\ lo <= bv_unsigned sp - Df /\ tp = Z_to_bv 64 GzCallConcU.gzc_RATPU /\ bv_unsigned sp <= 2^47.
  Proof.
    intros Tf m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0.
    destruct (GzZrC1bU.zcpre_mem Df Tf m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

   
  Definition KEXITP (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d0 : DS) (LB LBL0 : list block)
      (lo B p : Z) (g0 : gzst) (j : list byte) (m1 : mem) (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop)
      : Prop :=
    forall (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    GzFlC9cU.INVF Df d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 mF stF dF LBLF fcF gF -> GzZrC0U.ZWH mF dF LBLF p gF ->
    Q ((r, gF), dF) stF
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (ret_pc ra) fcF None mF (seg_rom PS)).

   
  Lemma stepK_comp : forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
      (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem),
    GzZrC0U.ZCPRE Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> 0 < p -> p + 248 <= 2^47 ->
    forall (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    KEXITP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo B p g0 j m1 Q ->
    forall (fl : Z) (g2 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    0 <= fl <= 4 ->
    GzFlC9cU.INVF Df d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m st d LBL fc g2 -> GzZrC0U.ZWH m d LBL p g2 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> DState.d_alloc_n d + Tc < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 [] fl)
                             (fun rg => KC rg hk)) d) st
      Q
      (MS (mkR RAC (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 p)
               (Z_to_bv 64 fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom PS)).
  Proof.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 MU1 WM1 Hp HPH Q KX
      fl g2 m st d LBL fc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Hfl INV2 HW2 SW2 HB2.
    destruct (pre0F 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (HAT & Hlo & Etp & HSH).
    pose proof (@ATOP_lo rc) as AL.
    assert (Ek : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof HW2 as (Hmd2 & Hrep2 & Hhv2 & Hwh2 & HIH2).
    pose proof (proj1 Hwh2) as W2.
    pose proof INV2 as (P1 & CPI & _).
    pose proof CPI as (_ & _ & NDI & LTI & _).
    pose proof (P1 Dc Tc RAC HDc0 HDc HTc0 HB2 rac_even) as PREC.
    pose proof PREC as [_ XPC]. destruct XPC as (_ & _ & _ & _ & _ & _ & _ & _ & Han & _).
    apply (GzFlC8U.callee_seq_k (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 [] fl) KC
             (fun _ => 8) 8 8 (gz_blks g2)
             (fun r kept => GzWriteRun.wrel g2 (fst (fst r), snd (fst r)) kept /\ GzCompRunPf.bf g2 (snd (fst r)))
             d st
             (GzZrC0U.ZCPOST RAC (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp (Z_to_bv 64 p) (Z_to_bv 64 fl)
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g2 d)
             _ _
             (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzCompRunPf.comp_x_full g2 fl W2 ltac:(lia)))
             (fun _ => Z.le_refl 8) KC_lfr (fun a kept gh _ _ => KC_run a gh) SW2
             (proj1 (GzZrC9hU.zwh_blks _ _ _ _ _ HW2)) (proj2 (GzZrC9hU.zwh_blks _ _ _ _ _ HW2)) NDI LTI Han ltac:(lia)).
    - exact (HCOMP RAC (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
               (Z_to_bv 64 p) (Z_to_bv 64 fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
               p g2 fl [] lo B ltac:(apply unsigned_lit; lia) ltac:(apply signed_lit; lia) ltac:(lia) HW2
               (fun a E Hav => False_ind _ (wok_gpat0 g2 a (proj1 W2) E Hav)) (fun _ => eq_refl) PREC).
    - intros [[r g3] e] es d1 st1 ms1 [WR BF] EVO Ent Ean1 Esc1 Ecf1 SW1 OKP HQ1.
      unfold GzZrC0U.ZCPOST, GzWriteS.gz_c_post, GzWriteS.gz_w_post in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m3 & LBL3
                       & Ems & CP3 & BK3 & LK3 & HW3 & _).
      subst ms1.
      destruct WR as (W3 & PERM & Eself & _). cbn [fst snd] in W3, PERM, Eself.
      cbv beta in Ent.
      assert (BREL : forall b0, In b0 (gz_blks g3) -> In b0 (gz_blks g2) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (fl_kept_fresh es (DState.d_alloc_n d) (gz_blks g2) b0 ltac:(lia) ltac:(lia) EVO Hb0). }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1).
      { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      pose proof (GzFlC9cU.inv_post Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 s0 s1 j m1 PRE0 HDf
                    m st d LBL fc m3 st1 d1 LBL3 fc' g2 g3 INV2 HW2 CP3 BK3 LK3 OKP HW3 Eself BREL Esc1 Ecf1 AM) as INV3.
      unfold KC. cbv beta iota.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 _ _)). apply implM_ret.
      rewrite rac_ret.
      pose proof HW3 as (Hmd3 & Hrep3 & Hhv3 & Hwh3 & HIH3).
      pose proof Hrep3 as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                           HS3 & Hc3 & L1 & L2 & L3 & L4 & Hr3 & _).
      destruct (ranges_fl g3 Hr3) as (_ & HEr3 & _ & _).
      pose proof INV3 as (_ & _ & _ & _ & _ & FR3 & _).
      pose proof CP3 as [DP3 _]. destruct DP3 as (_ & STK3 & _). rewrite Ek in STK3.
      apply (GzFlushW2U.flush_after_compU RAC gp tp u0 u1 u2 (Z_to_bv 64 r) ua1 ua2 ua3 ua4 ua5 ua6 ua7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m3 p fl lo g3 pa ma ia oa nx sx jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2 sp j s1 s0 ra _ Hp HPH HEr3 Hc3 L1 L2 L3 L4 FR3 STK3 ltac:(lia) ltac:(lia) HSH).
      intros _.
      exact (KX (gz_err g3) g3 m3 st1 d1 LBL3 fc' u0 u1 u2 ua1 (Z_to_bv 64 p) ua3 ua4 ua5
               ua6 ua7 u3 u4 u5 u6 F' INV3 HW3).
  Qed.

   
  Lemma stepK_zero : forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
      (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem),
    GzZrC0U.ZCPRE Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> 0 < p -> p + 248 <= 2^47 ->
    forall (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    KEXITP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo B p g0 j m1 Q ->
    forall (fl : Z) (g1 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
      (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    0 <= fl <= 4 ->
    GzFlC9cU.INVF Df d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m st d LBL fc g1 -> GzZrC0U.ZWH m d LBL p g1 ->
    0 < gz_skip g1 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> DState.d_alloc_n d + Tz < 2^31 ->
    DState.d_alloc_n d + 8 + Tc < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                             (fun a => KZ fl a hk)) d) st
      Q
      (MS (mkR RAZ (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 p)
               (Z_to_bv 64 fl) (Z_to_bv 64 4) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom PS)).
  Proof.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 MU1 WM1 Hp HPH Q KX
      fl g1 m st d LBL fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Hfl INV1 HW1 HSK SW1 HBZ HBC.
    destruct (pre0F 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (HAT & Hlo & Etp & HSH).
    pose proof (@ATOP_lo rc) as AL.
    assert (Ek : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof HW1 as (Hmd1 & Hrep1 & Hhv1 & Hwh1 & HIH1).
    pose proof (proj1 Hwh1) as W1.
    pose proof INV1 as (P1 & CPI & _).
    pose proof CPI as (_ & _ & NDI & LTI & _).
    pose proof (P1 Dz Tz RAZ HDz0 HDz HTz0 HBZ raz_even) as PREZ.
    pose proof PREZ as [_ XPZ]. destruct XPZ as (_ & _ & _ & _ & _ & _ & _ & _ & Han & _).
    apply (GzFlC8U.callee_seq_k (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1) (KZ fl)
             (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 8 (gz_blks g1)
             (fun r kept => GzWriteRun.wrel g1 r kept /\ (fst r = 0 \/ fst r = -1))
             d st
             (GzZrC0bU.ZWPOST5 GzZrC0U.ZWH RAZ (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp (Z_to_bv 64 p) (Z_to_bv 64 fl)
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g1 d)
             _ _ (zero_runLd g1 W1 HSK) n_zero_le (KZ_lfr fl)
             (fun a kept gh HR SW => KZ_run fl a gh ltac:(lia) (proj1 (proj1 HR)) SW) SW1
             (proj1 (GzZrC9hU.zwh_blks _ _ _ _ _ HW1)) (proj2 (GzZrC9hU.zwh_blks _ _ _ _ _ HW1)) NDI LTI Han ltac:(lia)).
    - exact (HZERO RAZ (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 fl)
               (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 4) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g1 lo B ltac:(apply unsigned_lit; lia) HW1 HSK PREZ).
    - intros [r g2] es d2 st2 ms2 [WR RES] EVO Ent Ean2 Esc2 Ecf2 SW2 OKP HQ2.
      unfold GzZrC0bU.ZWPOST5 in HQ2. cbv beta iota in HQ2.
      destruct HQ2 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                       & Ems & CP2 & BK2 & LK2 & HW2).
      subst ms2.
      destruct WR as (W2 & PERM & Eself & _). cbn [fst snd] in W2, PERM, Eself, RES.
      cbv beta in Ent. pose proof (n_zero_le (r, g2)) as Hn8.
      assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 8) by lia.
      assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks g1) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (fl_kept_fresh es (DState.d_alloc_n d) (gz_blks g1) b0 ltac:(lia) ltac:(lia) EVO Hb0). }
      assert (AM2 : DState.d_alloc_n d <= DState.d_alloc_n d2 <= DState.d_alloc_n d + 8).
      { rewrite Ean2. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      pose proof (GzFlC9cU.inv_post Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 s0 s1 j m1 PRE0 HDf
                    m st d LBL fc m2 st2 d2 LBL2 fc' g1 g2 INV1 HW1 CP2 BK2 LK2 OKP HW2 Eself BREL Esc2 Ecf2 (proj1 AM2))
        as INV2.
      rewrite raz_ret.
      destruct RES as [-> | ->].
      +  
        destruct (GzCompRunPf.comp_x_full g2 fl W2 ltac:(lia) (ZHooksS.gs0 d2) SW2) as (ac & ghc & esc & Ec & _).
        apply (GzErrorNullU.zliftS_run_eq _
                 (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 [] fl)
                              (fun rg => KC rg hk)) d2 st2 _ _ (comp_tail_eq g2 fl (ZHooksS.gs0 d2) ac ghc Ec)).
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        eapply (GzFlushW2U.flush_zero_ok_to_compU RAZ gp tp u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m2 p fl 0 sp _ ltac:(lia) ltac:(lia)).
        exact (stepK_comp m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 PRE0 MU1 WM1 Hp HPH Q KX fl g2 m2 st2 d2 LBL2 fc' u0 u1 u2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) ua4 ua5 ua6 ua7
                 u3 u4 u5 u6 F' Hfl INV2 HW2 SW2 ltac:(lia)).
      +  
        apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (gz_err g2, g2)) d2 st2 _ _ eq_refl).
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d2 st2 _ _)). apply implM_ret.
        pose proof HW2 as (Hmd2 & Hrep2 & Hhv2 & Hwh2 & HIH2).
        pose proof Hrep2 as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 &
                             zr2 & HS2 & Hc2 & L1 & L2 & L3 & L4 & Hr2 & _).
        destruct (ranges_fl g2 Hr2) as (_ & HEr2 & _ & _).
        pose proof INV2 as (_ & _ & _ & _ & _ & FR2 & _).
        pose proof CP2 as [DP2 _]. destruct DP2 as (_ & STK2 & _). rewrite Ek in STK2.
        apply (GzFlushW2U.flush_zero_failU RAZ gp tp u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m2 p fl lo g2 pa ma ia oa nx sx jk hw ef rs fn ni no ao
                 pad1 pad2 zr1 zr2 sp j s1 s0 ra _ Hp HPH HEr2 Hc2 L1 L2 L3 L4 FR2 STK2 ltac:(lia) ltac:(lia) HSH).
        intros _.
        exact (KX (gz_err g2) g2 m2 st2 d2 LBL2 fc' u0 u1 u2 (Z_to_bv 64 fl) (Z_to_bv 64 p)
                 (Z_to_bv 64 (-1)) ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV2 HW2).
  Qed.

   
  Lemma stepK_after_err : forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word)
      (fc0 : bv 32) (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem),
    GzZrC0U.ZCPRE Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> 0 < p -> p + 248 <= 2^47 ->
    forall (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    KEXITP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo B p g0 j m1 Q ->
    forall (flush : Z) (g1 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
      (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    gz_s32 flush ->
    GzFlC9cU.INVF Df d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m st d LBL fc g1 -> GzZrC0U.ZWH m d LBL p g1 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> DState.d_alloc_n d + 16 < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzFlC8U.K1 g1 flush hk) d) st
      Q
      (MS (mkR RAE (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 flush)
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F RAE fc None m (seg_rom PS)).
  Proof.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 MU1 WM1 Hp HPH Q KX
      flush g1 m st d LBL fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Hs32 INV1 HW1 SW1 HB1.
    destruct (pre0F 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (HAT & Hlo & Etp & HSH).
    pose proof (@ATOP_lo rc) as AL.
    assert (Ek : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof HW1 as (Hmd1 & Hrep1 & Hhv1 & Hwh1 & HIH1).
    pose proof (proj1 Hwh1) as W1.
    pose proof Hrep1 as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                         HS1 & Hc1 & L1 & L2 & L3 & L4 & Hr1 & _).
    destruct (ranges_fl g1 Hr1) as (HMr & HEr & HAr & HSr).
    pose proof INV1 as (_ & CPI & _ & _ & _ & FR1 & _).
    unfold gz_s32 in Hs32.
    destruct ((flush <? 0) || (ZW_FINISH <? flush)) eqn:FL.
    -  
      apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (ZW_STREAM_ERROR, g1)) d st _ _).
      { cbv beta. unfold GzFlC8U.K1. rewrite FL. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d st _ _)). apply implM_ret.
      assert (Hbad : flush < 0 \/ 4 < flush).
      { apply Bool.orb_true_iff in FL. unfold ZW_FINISH in FL. destruct FL as [E|E]; apply Z.ltb_lt in E; lia. }
      pose proof CPI as [DPI _]. destruct DPI as (_ & STK & _). rewrite Ek in STK.
      apply (GzFlushW2U.flush_bad_flagU RAE gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m p flush lo sp j s1 s0 ra _ ltac:(lia) Hbad FR1 STK ltac:(lia) ltac:(lia) HSH).
      intros _.
      exact (KX ZW_STREAM_ERROR g1 m st d LBL fc t0 t1 t2 a1 (Z_to_bv 64 4) a3 a4 a5 a6 a7
               t3 t4 t5 t6 F INV1 HW1).
    - assert (HF : 0 <= flush <= 4).
      { apply Bool.orb_false_iff in FL. destruct FL as [E1 E2]. apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
        unfold ZW_FINISH in E2. lia. }
      pose proof W1 as [Wk _]. unfold gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & HSK0 & _).
      destruct (Z.eq_dec (gz_skip g1) 0) as [SK|SK].
      +  
        destruct (GzCompRunPf.comp_x_full g1 flush W1 ltac:(lia) (ZHooksS.gs0 d) SW1) as (ac & ghc & esc & Ec & _).
        apply (GzErrorNullU.zliftS_run_eq _
                 (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                              (fun rg => KC rg hk)) d st _ _).
        { cbv beta. rewrite (K1_skip0 g1 flush (ZHooksS.gs0 d) FL ltac:(apply Z.eqb_eq; exact SK)).
          exact (comp_tail_eq g1 flush (ZHooksS.gs0 d) ac ghc Ec). }
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        eapply (GzFlushW2U.flush_to_compU RAE gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc m p flush g1 pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 sp _
                  Hp HPH HF SK Hc1 L1 L2 L3 L4).
        exact (stepK_comp m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 PRE0 MU1 WM1 Hp HPH Q KX flush g1 m st d LBL fc t0 t1 t2 (Z_to_bv 64 4) a3 a4 a5 a6 a7 t3 t4 t5 t6 F HF
                 INV1 HW1 SW1 ltac:(lia)).
      +  
        apply (GzErrorNullU.zliftS_run_eq _
                 (fun hk => ZIface.sbind (gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                              (fun a => KZ flush a hk)) d st _ _
                 (K1_zero g1 flush (ZHooksS.gs0 d) FL ltac:(apply Z.eqb_neq; exact SK))).
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        eapply (GzFlushW2U.flush_to_zeroU RAE gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc m p flush g1 pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 sp _
                  Hp HPH HF SK HSr Hc1 L1 L2 L3 L4).
        exact (stepK_zero m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 PRE0 MU1 WM1 Hp HPH Q KX flush g1 m st d LBL fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HF INV1 HW1
                 ltac:(lia) SW1 ltac:(lia) ltac:(lia)).
  Qed.

   
  Lemma stepK_err : forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
      (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem),
    GzZrC0U.ZCPRE Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 -> 0 < p -> p mod 8 = 0 ->
    p + 248 <= 2^47 ->
    forall (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    KEXITP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo B p g0 j m1 Q ->
    forall (flush : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    gz_s32 flush ->
    GzFlC9cU.INVF Df d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m1 st0 d0 LBL0 fc0 g0 -> GzZrC0U.ZWH m1 d0 LBL0 p g0 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g0)
                             (fun _ => GzFlC8U.K1 (GzFlAU.gz_err0U g0) flush hk)) d0) st0
      Q
      (MS (mkR RAE (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 flush)
               (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gz_error) fc0 None m1 (seg_rom PS)).
  Proof.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 MU1 WM1 Hp Hal HPH Q KX
      flush t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Hs32 INV1 HW1.
    destruct (pre0F 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (HAT & Hlo & Etp & HSH).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (fl_sys_wf_pre Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as SW0.
    pose proof PRE0 as [_ XP0]. destruct XP0 as (_ & _ & _ & _ & _ & _ & _ & _ & Han0 & Hbud0 & _).
    pose proof HW1 as (Hmd1 & Hrep1 & Hhv1 & Hwh1 & HIH1).
    pose proof (proj1 Hwh1) as W0.
    destruct (GzFlAU.gzrep_fieldsCU m1 (Lof d0 LBL0) p g0 Hrep1) as (pa & ma & ia & oa & C120 & C128 & RS & HS & Hr & Hap).
    destruct (ranges_fl g0 Hr) as (_ & HEr & _ & _).
    pose proof INV1 as (P1 & CPI & _).
    pose proof CPI as [DPI _]. destruct DPI as (_ & _ & _ & _ & LR1 & _).
    pose proof RS as (_ & _ & MSG & _).
    destruct HS as (kS & EkS & AkS & SkS).
    assert (HKS : exists kS : block, In kS LBL0 /\ blk_addr kS = p /\ 248 <= blk_size kS).
    { exists kS. split; [exact (LibBlkMap.bmap_In _ _ _ _ EkS)| split; [exact AkS| lia]]. }
    assert (HAPART : forall (b : N) (s : list Z) (k : block), gz_msg g0 = GzMsg b s -> Lof d0 LBL0 b = Some k ->
              blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k).
    { intros b s k EM Lk. exact (Hap b k (in_owned_msg g0 b s EM) Lk). }
    assert (IDS : GzCloseCalleeS.ids_listed GzCallConcU.gzc_bmapU d0 LBL0 (GzCloseCalleeS.msg_frees g0)).
    { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
      destruct (gz_msg g0) as [|bm sm] eqn:EMSG; [split; [constructor| intros b []]|].
      destruct (gz_err g0 =? Z_MEM_ERROR); [split; [constructor| intros b []]|].
      split; [constructor; [intros Hn; inversion Hn| constructor]|].
      intros b [<-|[]].
      assert (Hb : In bm (gz_blks g0))
        by (change (gz_blks g0) with (gz_self g0 :: gz_owned g0); right; exact (in_owned_msg g0 bm sm EMSG)).
      destruct HIH1 as (_ & HIN & _).
      destruct (HIN bm Hb) as (km & Ekm & Ikm).
      split; [| exists km; split; [exact Ekm| exact Ikm]].
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LR1 Ekm). discriminate. }
    pose proof (P1 DE GzOpenS.GZERROR_TICKS RAE HDE0 HDE2 ltac:(unfold GzOpenS.GZERROR_TICKS; lia)
                  ltac:(unfold GzOpenS.GZERROR_TICKS; lia) rae_even) as PREE.
    refine (GzFlC8U.callee_seq (fun hk => GzErrorS.gz_msg_free_h hk g0) (fun _ hk => GzFlC8U.K1 (GzFlAU.gz_err0U g0) flush hk)
              (fun _ => 0) 0 (gz_blks g0) (fun _ _ => True) d0 st0 _ _ _
              (msg_free_runLd g0 (gz_blks g0) (proj1 (proj2 W0)) (Permutation_refl _))
              (fun _ => GzFlC8U.K1_lfr _ _)
              (fun _ _ gh _ SW => GzFlC8U.K1_run _ _ gh (GzErrorRun.gz_error_m_wokw g0 Z_OK None None W0) SW)
              SW0
              (GzErrorNullU.gz_error_null_spec_zSU DE HDE RAE (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                 (Z_to_bv 64 p) (Z_to_bv 64 flush) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc0 m1 st0 d0 LB LBL0 p ma g0 lo B
                 ltac:(apply unsigned_lit; lia) (conj Hp Hal) ltac:(apply unsigned_lit; lia) ltac:(apply unsigned_lit; lia)
                 C120 HEr C128 MSG HKS HAPART IDS PREE) _).
    intros [] es d2 st2 ms2 _ EVO Ent Ean Esc Ecf SW2 HQ1.
    unfold GzCloseCalleeS.callee_post in HQ1. cbv beta iota in HQ1.
    destruct HQ1 as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                     & Ems & CP2 & FP2 & C120' & C128').
    subst ms2.
    pose proof FP2 as (FE & _).
    assert (Eal : DState.d_alloc_n d2 = DState.d_alloc_n d0) by (rewrite FE; reflexivity).
    destruct (GzFlC9cU.inv_err Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 s0 s1 j m1 PRE0 HDf st2 d2 m2 LBL2 fc'
                INV1 HW1 CP2 FP2 C120' C128') as (INV2 & HW2).
    rewrite rae_ret.
    exact (stepK_after_err m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
             PRE0 MU1 WM1 Hp HPH Q KX flush (GzFlAU.gz_err0U g0) m2 st2 d2 LBL2 fc' u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7
             u3 u4 u5 u6 F' Hs32 INV2 HW2 SW2 ltac:(lia)).
  Qed.

   
  Lemma inv_exitK : forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
      (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem),
    GzZrC0U.ZCPRE Df 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
    KEXITP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo B p g0 j m1
      (QK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo p g0 m0 B).
  Proof.
    intros m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 PRE0 MU1 WM1
      r gF mF stF dF LBLF fcF t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' INV HW.
    destruct INV as (_ & CP & BK & LK & _ & FR & _).
    destruct (pre0F 16 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (HAT & Hlo & Etp & HS).
    pose proof (@ATOP_lo rc) as AL.
    assert (Ek : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    unfold GzFlushPS5K.gzflush_postK. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [reflexivity|].
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    split.
    - apply (GzZrC9aU.zpost_wf Df 16 m0 st0 d0 LB LBL0 ra sp (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc0 fcF lo B m1 mF mF
               (GzFlC9cU.Xe d0 LBL0 p g0) (GzFlC9cU.Xe d0 LBL0 p g0) stF dF LBLF PRE0).
      + rewrite Ek. lia.
      + intros x Hx _. apply MU1. cbn [outside]. rewrite Ek in Hx. split; [lia| exact I].
      + exact WM1.
      + exact (GzZrC1U.cpost_shrink (Z_to_bv 64 (bv_unsigned sp + -32)) tp LB LBL0 LBLF (GzFlC9cU.Xe d0 LBL0 p g0)
                 (GzFlC9cU.Fr LB LBL0 sp) lo B m1 mF stF dF fcF CP (fun a Ha => or_intror Ha)).
      + intros x _ _. reflexivity.
      + apply wmono_refl.
      + exact MIF.
      + rewrite Ek. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
        cbn [GzFlC9cU.fr32 cells_size csize] in STK.
        replace (bv_unsigned sp + -32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in STK by lia.
        exact STK.
      + intros a Ha. left. exact Ha.
    - split; [exact BK|]. split; [exact LK|].
      split; [exact Hrep|]. split; [exact HIH|].
      split; [intros HR; rewrite Hmd in HR; unfold GZ_WRITE, GZ_READ in HR; lia|].
      intros _. split; [exact Hhv| exact Hwh].
  Qed.

   
  Theorem gzflush_atKU : @GzFlushSU5K.gzflush_spec_sU5K_stmt rc PS GzCallConcU.gzc_SYS_BU AddrUS.f_gzflush
    GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU
    GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC Df.
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g flush lo B Hfl Hs32 [PRE HPTR] _ _.
    assert (Hal : p mod 8 = 0) by exact (proj2 HPTR).
    destruct PRE as (Ha0 & Hp & Hrep & HIH & HRD & HWR & CP).
    change (GzZrC0U.ZCPRE Df 16 m st d LB LBL ra sp tp fc lo B) in CP.
    assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof (word_of_signed a1 flush Hfl) as Ea1. subst a1.
    destruct (pre0F 16 m st d LB LBL ra sp tp fc lo B CP) as (HAT & Hlo & Etp & HSH).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (GzZrC1bU.zcpre_mem Df 16 m st d LB LBL ra sp tp fc lo B CP) as (MI & ST & _).
    pose proof CP as [DP XP]. destruct DP as (RH & _).
    destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & Han & Hbud & _).
    pose proof Hrep as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (ranges_fl g Hr) as (HMr & HEr & HAr & _).
    destruct HS as (k & Ek & Eka & Hks).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Ek) as Ik.
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik))
      as (_ & _ & Hbel).
    assert (HPH : p + 248 <= 2^47) by lia.
    assert (PSP : p + 248 <= bv_unsigned sp - 32) by lia.
    unfold GzFlushPS.gzflush_z.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:RF.
    -  
      apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (ZW_STREAM_ERROR, g)) d st _ _).
      { cbv beta. unfold GzFlushM.gzflush_m. rewrite RF. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d st _ _)). apply implM_ret.
      assert (Hbad : gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)).
      { apply Bool.orb_true_iff in RF. destruct RF as [R1|R1].
        - left. apply Bool.negb_true_iff in R1. apply Z.eqb_neq in R1. exact R1.
        - right. apply Bool.andb_true_iff in R1. destruct R1 as [R1 R2]. apply Bool.negb_true_iff in R1.
          apply Z.eqb_neq in R1. apply Z.eqb_eq in R2. split; [exact R1| exact R2]. }
      apply (GzFlushW1U.flush_refuseU ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx sx jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2 lo _ Hp HPH Hal HMr HEr HAr Hbad Hc L1 L2 L3 L4 ST ltac:(lia) ltac:(lia) HSH
               (or_introl PSP) MI).
      intros a2' a3' a4' m' ST' MU' WM' MI' _.
       
      assert (AGR : forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)).
      { intros a [Ha|(b1 & k1 & _ & _ & Ek1 & Ha)].
        - apply MU'. unfold wa. rewrite unsigned_lit by lia. cbn [outside]. split; [lia| exact I].
        - destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k1 RH
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek1))) as (H0 & _ & H2).
          apply MU'. unfold wa. rewrite unsigned_lit by lia. cbn [outside]. split; [lia| exact I]. }
      assert (Hrep' : gzrep PS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (Lof d LBL) p g)
        by exact (GzStateP.gzrep_agree PS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m' (Lof d LBL) (Lof d LBL) p g
                    GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep WM'
                    (fun _ _ => eq_refl) AGR).
      unfold GzFlushPS5K.gzflush_postK. cbv beta iota.
      exists t0, t1, t2, (Z_to_bv 64 flush), a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|].
      split.
      { exact (GzDpostSeqP.gz_call_post_frame GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                 GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                 GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                 GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_stkU
                 GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                 Df 16 m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 32) m' _ CP ltac:(lia) MU' WM' MI' ST'). }
      split; [intros x e L; left; exact L|].
      split; [intros x e kk _ _ Ekx; exact (LibBlkMap.bmap_In _ _ _ _ Ekx)|].
      split; [exact Hrep'|]. split; [exact HIH|]. split; [exact HRD|].
      intros HW1. destruct (HWR HW1) as (Hhv & Hwh).
      destruct (GzZrC9cU.zwh_agree p m m' d LBL g (conj HW1 (conj Hrep (conj Hhv (conj Hwh HIH)))) WM' AGR)
        as (_ & _ & Hhv' & Hwh' & _).
      split; [exact Hhv'| exact Hwh'].
    -  
      apply Bool.orb_false_iff in RF as RF'. destruct RF' as [R1 R2].
      apply Bool.negb_false_iff in R1. apply Z.eqb_eq in R1.
      assert (HOK : gz_err g = 0 \/ gz_again g <> 0).
      { apply Bool.andb_false_iff in R2. destruct R2 as [R2|R2].
        - left. apply Bool.negb_false_iff in R2. apply Z.eqb_eq in R2. exact R2.
        - right. apply Z.eqb_neq in R2. exact R2. }
      destruct (HWR R1) as (Hhv & Hwh).
      assert (HW : GzZrC0U.ZWH m d LBL p g) by exact (conj R1 (conj Hrep (conj Hhv (conj Hwh HIH)))).
      apply (GzErrorNullU.zliftS_run_eq _
               (fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => GzFlC8U.K1 (GzFlAU.gz_err0U g) flush hk))
               d st _ _ (GzFlC8U.flush_m_go g flush (ZHooksS.gs0 d) RF)).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (GzFlushW1U.flush_to_errorU ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx sx jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 lo _ Hp HPH Hal HMr HEr HAr R1 HOK Hc L1 L2 L3 L4 ST ltac:(lia) ltac:(lia) HSH
                (or_introl PSP) MI).
      intros a3' a4' m1 j FR1 ST1 MU1 WM1 MI1 _.
      assert (PRE1 : GzZrC0U.ZCPRE (Df - 32) 0 m1 st d LB LBL RAE (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo B).
      { replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
        exact (GzFlC9cU.zpre_push32 Df 16 (Df - 32) 0 m m1 st d LB LBL ra RAE sp tp fc lo B CP ltac:(lia) ltac:(lia)
                 ltac:(lia) ltac:(lia) rae_even MU1 WM1 MI1
                 ltac:(replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia; exact ST1)). }
      destruct (GzFlC9cU.inv_init Df 16 m st d LB LBL ra sp tp fc lo B p g s0 s1 j m1 CP HDf RAE PRE1 ltac:(lia) MU1 WM1
                  HW MI1 ST1 FR1) as (INV1 & HW1).
      exact (stepK_err m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 CP MU1 WM1 Hp Hal HPH _
               (inv_exitK m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 CP MU1 WM1)
               flush t0 t1 t2 a3' a4' a5 a6 a7 t3 t4 t5 t6 F Hs32 INV1 HW1).
  Qed.
End FlushStepsU.
