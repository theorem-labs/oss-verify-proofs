(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_deflateA Zlib_iface ZA_env L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_trees_iface Z_dresetA Z_dresetA3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzDeflCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWB Require WA_DReset WA_RKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DReset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateReset14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWB Require WA_DResetBr14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Zrd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzZrdB GzDeflB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** DST as DSTi (the trees' descriptor words read as any words; GzW/DReset's [DST_DSTi] at the ASan image) *)
Lemma DST_DSTiA : forall m L s, DST haI bsegs m L s -> DSTi haI bsegs m L s.
Proof.
  intros m L s [A B C D Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend LENS LAY].
  constructor; try assumption.
  destruct B as (h1 & h2 & h3 & HB).
  exists (wz (Z_drep.dl_As L + 212)), (wz (di_sl haI)), (wz (Z_drep.dl_As L + 2504)), (wz (di_sd haI)),
    (wz (Z_drep.dl_As L + 2748)), (wz (di_sbl haI)), h1, h2, h3.
  exact HB.
Qed.

(** interval facts (GzBInst/GzDeflB's, which its section generalizes over its variables) *)
Lemma outside_notin' : forall W a l h, outside W a -> In (l, h) W -> ~ (l <= a < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros a l h Ho Hin; [destruct Hin|].
  cbn in Ho. destruct Hin as [E|Hin].
  - inversion E; subst. intros Hr. destruct Ho as [Hx _]. lia.
  - destruct Ho as [_ Ho]. exact (IH a l h Ho Hin).
Qed.

Lemma outside_intro' : forall W a, (forall l h, In (l, h) W -> ~ (l <= a < h)) -> outside W a.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn; [exact I|].
  split; [pose proof (H l0 h0 (or_introl eq_refl)); lia| apply IH; intros l h Hin; exact (H l h (or_intror Hin))].
Qed.

Lemma disjoint_from_notin' : forall W b n l h x, disjoint_from W b n -> In (l, h) W -> b <= x < b + n -> ~ (l <= x < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros b n l h x D Hin Hx; [destruct Hin|].
  cbn in D. destruct D as [D0 D]. destruct Hin as [E|Hin].
  - inversion E; subst. lia.
  - exact (IH b n l h x D Hin Hx).
Qed.

Lemma notout_in' : forall W a, ~ outside W a -> exists l h, In (l, h) W /\ l <= a < h.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn in H; [exfalso; apply H; exact I|].
  destruct (Z_lt_le_dec a l0) as [A|A]; [| destruct (Z_lt_le_dec a h0) as [B|B]].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
  - exists l0, h0. split; [left; reflexivity| lia].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
Qed.

Section DRstA.
Context {St Cl DS IS : Type}.
Variable dx : DS -> deflate_state.
Variable sdx : DS -> deflate_state -> DS.
Variables (ds dw dp dh db : DS -> gptr).
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.

(** GzW/DInstance's [gd_reset_of] over the projections and the setter *)
Definition gd_reset_ofA (d : DS) : DS := sdx d (fst (deflateReset (dx d))).

Variable gops : gz_ops (@M St) gptr DS IS.
Hypothesis GRESET : forall d, gd_reset gops d = gd_reset_ofA d.
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.

Variable dinv : deflate_state -> Prop.
Local Notation zrdI := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation dblocksI := (dblocksA ds dw dp dh db).

Variable env : Cl -> St -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.
Variable C : Z.
Variable phi : DS -> Z.
Variable KR : Z.

(** [GzDeflCallsB.dreset_cspecA] at the instance, with premise (a) [dhome] (file; this local copy
    until the edit lands there) *)
Definition dreset_cspecAh : Prop :=
  forall (O : list (gptr * Z)) (S ni ai ti no ao to : Z) (d : DS) (b : bool) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_PUB) :: dstate_fp gaddr dblocksI S d) Kx ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) -> dhome gaddr dblocksI O S d ->
  call_contract_Ar gaddr env frame cl_live cl_frames RT nstep (cpc_of CDeflateReset) (cstack_of CDeflateReset)
    (cfk_of CDeflateReset) (C * phi d + KR) (fun d' => C * phi d')
    0 O (gret gops (gd_reset gops d)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells bsegs m S (zs_head ni ai ti no ao to p1 p2) /\ ti = d_tinA dx d /\ to = d_toutA dx d
       /\ zrdI b m S d /\ a0 = wz S /\ kx_off gaddr O sp Kx)
    (fun _ _ _ _ => [])
    (fun d' _ m' a0' =>
       a0' = gzw Z_OK /\ dblocksI d' = dblocksI d /\ d_tinA dx d' = 0 /\ d_toutA dx d' = 0
       /\ (exists p1' p2', rw_cells bsegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
       /\ zrdI true m' S d').

(** The walk's section hypotheses (at the instance: the runtime's facts), the call's table facts, the credit, the
    env facts GzDeflB's ENV_DENV takes, the keep law, and the model's facts at [dinv]. *)
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.
Hypothesis CPCR : cpc_of CDeflateReset = ZA_DRESET.
Hypothesis STKR : ZA_DR_STACK <= cstack_of CDeflateReset.
Hypothesis FKR : (ZA_FRAMES <= cfk_of CDeflateReset)%nat.
Hypothesis FKD : (ZA_FRAMES <= cfk_of CDeflate)%nat.
Hypothesis C1 : 1 <= C.
(* gzio: phi's equation at the states the
   contract reaches (dinv). *)
Hypothesis PHI : forall d, dinv (dx d) -> phi d = (3 * WcA (dx d) + 16382) / 16383.
Hypothesis KR0 : 0 <= KR.
Hypothesis ENV_MI : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv bsegs m.
Hypothesis ENV_LIB : forall c s m O sp tp lo, env c s m O sp tp lo -> LIB_A m.
Hypothesis LAW_KEEP : law_A_keep gaddr env frame cl_live cl_frames RT.
Hypothesis DR_OK : forall x, dinv x ->
  deflateStateCheck x = false /\ (ds_wrap x = 2 \/ ds_wrap x = -2) /\ 0 <= ds_level x <= 9
  /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768
  /\ 0 <= ds_lookahead x /\ 0 <= ds_sym_next x /\ 0 <= ds_match_available x.
Hypothesis DR_DINV : forall x, dinv x -> dinv (fst (deflateReset x)).
Hypothesis DR_LIVE : forall x, dinv x -> ds_status (fst (deflateReset x)) <> FINISH_STATE.
(* r1x: gzio's streams keep gzhead 0 (Z/RefDeflateRel's df_gzhead, in dinvq's dwf);
   with it the 1.4 walk's reset state is this model's (GzWA/WA_DResetBr14.dreset14_as_131). *)
Hypothesis DR_GZ : forall x, dinv x -> ds_gzhead x = 0.

(** a client byte outside the owned blocks is outside deflateReset's write set [dr_W] *)
Lemma w_client_dr : forall (Σ : rts RT) (m : mem) O sp lo S ni no d,
  ART RT Σ m -> call_ok RT Σ m sp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) ->
  forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
  outside (fp_of gaddr O) (bv_unsigned a) ->
  outside (dr_W (dl_io (dlayI ds dw dp dh db S d) ni no) lo (bv_unsigned sp)) (bv_unsigned a).
Proof.
  intros Σ m O sp lo S ni no d ART0 CALL OWN a HA Ho.
  pose proof CALL as (_ & LO0 & _ & _ & _).
  pose proof (af_sp0_win RT AF Σ m ART0) as W0.
  assert (NS : ~ (lo <= bv_unsigned a < bv_unsigned sp)).
  { intros Hr. unfold STACK_WIN in LO0.
    destruct HA as [H|[H|[H|[H|H]]]].
    - lia.
    - pose proof (client_static_range _ H). lia.
    - destruct H as (p & n & Hin & Ha). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & E & _).
      unfold STACK_WIN in E. lia.
    - destruct H as (f & k & Hin & Ha). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & E & _).
      unfold STACK_WIN in E. pose proof (fs_size_pos k). lia.
    - destruct H as (f & k & Hin & Ha). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (F0 & E & _).
      unfold STACK_WIN in E. pose proof (fs_size_pos k). unfold shad, SHB in Ha. pose proof (Z.div_le_mono (f + fs_size k) (rt_sp0 RT Σ - 8388608) 8 ltac:(lia) E) as D1.
      pose proof (Z.mul_div_le (rt_sp0 RT Σ - 8388608) 8 ltac:(lia)) as D2. lia. }
  unfold owned_in in OWN. rewrite Forall_forall in OWN.
  assert (OWS : forall l h, In (l, h) ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) -> ~ (l <= bv_unsigned a < h)).
  { intros l h Hin Hr. destruct (OWN (l, h) Hin) as (lo' & hi' & Hin' & L1 & H1).
    apply (outside_notin' _ _ _ _ Ho Hin'). cbn [fst snd] in *. lia. }
  apply outside_intro'. intros l h Hin.
  unfold dr_W in Hin. cbn [In] in Hin.
  destruct Hin as [E|[E|[E|[E|[]]]]]; inversion E; subst l h; clear E.
  - exact NS.
  - intros Hr. apply (OWS S (S + ZSTREAM_SIZE) (or_introl eq_refl)). cbn in Hr. unfold ZSTREAM_SIZE. lia.
  - intros Hr. apply (OWS (gaddr (ds d)) (gaddr (ds d) + 5968)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; left; reflexivity. }
    change (Z_drep.dl_As (dl_io (dlayI ds dw dp dh db S d) ni no)) with (gaddr (ds d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dh d)) (gaddr (dh d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ah (dl_io (dlayI ds dw dp dh db S d) ni no)) with (gaddr (dh d)) in Hr. lia.
Qed.

(** the caller's kept intervals are kept by deflateReset *)
Lemma kx_keep_dr : forall (Σ : rts RT) c s (m m' : mem) O sp tp lo S ni no d Kx,
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  mem_inv bsegs m -> mem_inv bsegs m' ->
  disj_all ((S, S + ZSTREAM_PUB) :: dstate_fp gaddr dblocksI S d) Kx -> kx_off gaddr O sp Kx ->
  wmono bsegs m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
             (dr_W (dl_io (dlayI ds dw dp dh db S d) ni no) lo (bv_unsigned sp)) m m' ->
  keeps bsegs Kx m m'.
Proof.
  intros Σ c s m m' O sp tp lo S ni no d Kx HE ART0 CALL MI MI' DJ KX WM PRES x Hx.
  split; [| apply WM].
  pose proof HE as (_ & _ & HLV & _).
  pose proof CALL as (_ & LO0 & _ & _ & _).
  destruct (notout_in' Kx (bv_unsigned x) Hx) as (l & h & Hin & Hr).
  unfold disj_all in DJ. rewrite Forall_forall in DJ. pose proof (DJ (l, h) Hin) as DJi. cbn [fst snd] in DJi.
  unfold kx_off in KX. rewrite Forall_forall in KX. pose proof (KX (l, h) Hin) as KXi. cbn [fst snd] in KXi.
  destruct (Z_lt_le_dec (bv_unsigned x) USTACK_TOP) as [Hu|Hu].
  2: { rewrite (mem_inv_none_above m' x MI' Hu), (mem_inv_none_above m x MI Hu). reflexivity. }
  assert (CL : aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned x)
               /\ (bv_unsigned x < lo \/ bv_unsigned sp <= bv_unsigned x)).
  { destruct KXi as [OWi|SPi]; [| split; [left; lia| right; lia]].
    unfold owned_in in OWi. rewrite Forall_forall in OWi.
    destruct (OWi (l, h) (or_introl eq_refl)) as (lo' & hi' & Hin' & L1 & H1). cbn [fst snd] in L1, H1.
    unfold fp_of in Hin'. apply in_map_iff in Hin' as ([p n] & E & Hpn). cbn [fst snd] in E. inversion E; subst lo' hi'.
    clear E. rewrite Forall_forall in HLV. pose proof (HLV (p, n) Hpn) as L2. cbn [fst snd] in L2.
    pose proof (af_live_range RT AF Σ m _ _ ART0 L2) as (_ & E2 & _). unfold STACK_WIN in E2, LO0.
    split; [right; right; left; exists (gaddr p), n; split; [exact L2| lia]| left; lia]. }
  destruct CL as [CL NS].
  apply PRES; [exact CL|].
  assert (W1 : forall l' h', In (l', h') ((S, S + ZSTREAM_PUB) :: dstate_fp gaddr dblocksI S d) ->
                 ~ (l' <= bv_unsigned x < h')).
  { intros l' h' Hin'. exact (disjoint_from_notin' _ l (h - l) l' h' (bv_unsigned x) DJi Hin' ltac:(lia)). }
  apply outside_intro'. intros l' h' Hin'.
  unfold dr_W in Hin'. cbn [In] in Hin'.
  destruct Hin' as [E|[E|[E|[E|[]]]]]; inversion E; subst l' h'; clear E.
  - lia.
  - intros Hr'. cbn in Hr'. destruct (Z_lt_le_dec (bv_unsigned x) (S + ZSTREAM_PUB)) as [A|A].
    + apply (W1 S (S + ZSTREAM_PUB) (or_introl eq_refl)). lia.
    + apply (W1 (S + ZSTREAM_PUB) (S + ZSTREAM_SIZE)); [unfold dstate_fp; right; left; reflexivity|].
      unfold ZSTREAM_PUB, ZSTREAM_SIZE in *. lia.
  - intros Hr'. apply (W1 (gaddr (ds d)) (gaddr (ds d) + 5968)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; left; reflexivity. }
    change (Z_drep.dl_As (dl_io (dlayI ds dw dp dh db S d) ni no)) with (gaddr (ds d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dh d)) (gaddr (dh d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ah (dl_io (dlayI ds dw dp dh db S d) ni no)) with (gaddr (dh d)) in Hr'. lia.
Qed.

(** the reset state's stream fields and the fields [phi] reads *)
Lemma rst_fields : forall x, deflateStateCheck x = false -> (ds_wrap x = 2 \/ ds_wrap x = -2) ->
  let x1 := fst (deflateReset x) in
  x1 = RefDeflateInitLib.LM (Trees.tr_init (RefDeflateInitLib.RK0 (WA_RKeep.rk_wrap x)))
  /\ cs_total_in (ds_strm x1) = 0 /\ cs_total_out (ds_strm x1) = 0 /\ msg_ptr haI (cs_msg (ds_strm x1)) = 0
  /\ cs_data_type (ds_strm x1) = 2 /\ cs_adler (ds_strm x1) = 0 /\ WcA x1 = 0.
Proof.
  intros x CHK WR. cbv zeta. rewrite (DReset.deflateReset_eq_any x CHK). cbn [fst].
  assert (E : DReset.rk_wrap x = WA_RKeep.rk_wrap x) by reflexivity. rewrite E.
  split; [reflexivity|].
  rewrite (WA_DReset.rk_wrap_gz_eq x WR).
  repeat split; reflexivity.
Qed.

Theorem gA_dreset_cspecA : dreset_cspecAh.
Proof.
  unfold dreset_cspecAh, call_contract_Ar.
  intros O S ni ai ti no ao to d b p1 p2 Kx DJ OWN HOME.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf
    HE PRE BS Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM HCR HLV HA.
  rewrite GRESET, GRET. rewrite CPCR in HA.
  destruct PRE as (HH & Eti & Eto & HZ & E0 & HKX).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof HE as (_ & HTP & _).
  set (L := dl_io (dlayI ds dw dp dh db S d) ni S) in *.
  assert (OWN' : owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (S, S + zlen (@nil Z)) :: fp_of gaddr (dblocksI d))).
  { unfold owned_in in OWN |- *. inversion OWN as [|iv l OW1 OWr]; subst.
    constructor; [exact OW1|]. constructor; [|exact OWr].
    destruct OW1 as (lo' & hi' & Hin' & L1 & H1). exists lo', hi'.
    refine (conj Hin' (conj L1 _)). cbn [fst snd] in H1 |- *. unfold zlen. cbn [length Z.of_nat].
    try unfold ZSTREAM_SIZE in H1. lia. }
  assert (DENV : denvA RT Σ m L (bv_unsigned sp) lo).
  { apply (ENV_DENV dx ds dw dp dh db dinv env cl_live cl_frames RT cfk_of FKD AF ENV_MI ENV_LIB
             Σ c s m O sp tp lo S ni S d b [] HE ART0 CALL OWN' HOME HZ); [lia| exact Hal| exact HCEIL]. }
  pose proof HZ as HZ'. unfold zrdA, zrdfA_of, zrdA_of in HZ'. cbv zeta in HZ'.
  destruct HZ' as (((p3 & resv & PR) & DSTd & DI) & _).
  destruct (DR_OK (dx d) DI) as (CHK & WR & HLV0 & HW & HHS & LA & SN & MA).
  pose proof (DR_GZ (dx d) DI) as GZ0.
  destruct (rst_fields (dx d) CHK WR) as (EX1 & T1 & T2 & M1 & DT1 & AD1 & WC1).
  set (x1 := fst (deflateReset (dx d))) in *.
  assert (ZS : rw_cells bsegs m (Z_drep.dl_S L)
                 (zs_rawA (Z_drep.dl_As L) ni ai ti no ao to p1 p2 (wz (msg_ptr haI (cs_msg (ds_strm (dx d)))))
                          (wz (cs_data_type (ds_strm (dx d)))) p3 (wz (cs_adler (ds_strm (dx d)))) resv)).
  { unfold zs_rawA. apply Zh_kit.rw_cells_app. split.
    - unfold zs_head in HH. exact HH.
    - unfold zs_priv_cells in PR. cbn in PR |- *. exact PR. }
  assert (DSTI : DSTi haI bsegs m L (dx d)) by (apply DST_DSTiA; apply DST_io; exact DSTd).
  unfold gd_reset_ofA. fold x1.
  eapply implMA_ret_cps with (P' := dpostA RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
      (dr_W L lo (bv_unsigned sp)) 0 m
      (fun v m' => v = wz 0
                   /\ rw_cells bsegs m' (Z_drep.dl_S L) (zs_rawA (Z_drep.dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 0) resv)
                   /\ DST haI bsegs m' L (set_matches (RefDeflateInitLib.LM (DeflateReset14.rk14 (WA_RKeep.rk_wrap (dx d)))) 0))).
  - eapply cps_conseq; [| intros c0 Ec; subst c0; exact HAp| intros c' H; exact H].
    apply (WA_DReset.deflateReset_proofG_gz RT AF AXF MSET TRINIT Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (Fcsr0.mkFc fc HF0) m L (dx d)
             ni ai ti no ao to p1 p2 (wz (msg_ptr haI (cs_msg (ds_strm (dx d))))) (wz (cs_data_type (ds_strm (dx d))))
             p3 (wz (cs_adler (ds_strm (dx d)))) resv lo).
    + exact (pin_fdfs_only PMc _ FDO).
    + exact (pin_mat_stable PMc _ MST).
    + exact E0.
    + exact HTP.
    + exact DSTI.
    + exact ZS.
    + exact CHK.
    + exact WR.
    + exact HLV0.
    + exact HW.
    + exact HHS.
    + exact DENV.
    + lia.
  - intros c' (Σ' & HP' & ZSM).
    split; [exact (proj2 (asta_unpin RT Σ' PMc (cfg_model cf) _ c' HP'))|].
    destruct ZSM as (ZL & ZF & ZP & ZV & ZC).
    exists Σ'. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (v & m' & HR & (ART' & MI' & WM & ST') & PRES & (EV & ZS' & DS')).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a).
      { intros a H1 _ Ho. exact (PRES a H1 (w_client_dr Σ m O sp lo S ni S d ART0 CALL OWN a H1 Ho)). }
      destruct (LAW_KEEP Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      pose proof HE as (_ & HTP' & HLV1 & HCL & HCF & HBD).
      destruct (PTR_SDX d x1) as (P1 & P2 & P3 & P4 & P5).
      rewrite (WA_DResetBr14.dreset14_as_131 (dx d) CHK GZ0) in DS'. rewrite <- EX1 in DS'.
      unfold zs_rawA in ZS'. apply Zh_kit.rw_cells_app in ZS'. destruct ZS' as [ZH' ZP'].
      split; [| exact (conj ART' (conj MI' ST'))].
      unfold gz_post. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (Fcsr0.fc_ok fc')|].
      split; [split; [exact Henv'| rewrite ZL, ZF; exact (conj HTP' (conj HLV1 (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split; [exact (kx_keep_dr Σ c s m m' O sp tp lo S ni S d Kx HE ART0 CALL (de_mi _ _ _ _ _ _ DENV) MI' DJ HKX WM PRES)|].
      cbv beta iota.
      split; [unfold gzw; rewrite EV; reflexivity|].
      split; [unfold dblocksA; rewrite P1, P2, P3, P4, P5; reflexivity|].
      split; [unfold d_tinA; rewrite DX_SDX; exact T1|].
      split; [unfold d_toutA; rewrite DX_SDX; exact T2|].
      split; [exists p1, p2; unfold zs_head; exact ZH'|].
      unfold zrdA, zrdfA_of, zrdA_of. rewrite DX_SDX, P1, P2, P3, P4, P5. cbv zeta.
      split; [split; [| split; [apply DST_io_back with (ni := ni) (no := S); exact DS'| exact (DR_DINV _ DI)]]|].
      * exists p3, resv. unfold zs_priv_cells. rewrite M1, DT1, AD1. cbn in ZP' |- *. exact ZP'.
      * intros _. exact (DR_LIVE _ DI).
    + cbv beta iota. split; [exact ZF|]. split.
      { rewrite !PHI by first [ assumption | rewrite DX_SDX; first [ assumption | exact (DR_DINV _ DI) ] ].
        rewrite DX_SDX, WC1.
        assert (0 <= WcA (dx d)) by (unfold WcA; pose proof (Z.div_pos (ds_sym_next (dx d)) 3 SN ltac:(lia)); lia).
        assert (0 <= (3 * WcA (dx d) + 16382) / 16383) by (apply Z.div_pos; lia).
        change ((3 * 0 + 16382) / 16383) with 0. nia. }
      split; [exact ZP|]. split; [exact ZV|]. split; [rewrite ZL; lia|].
      rewrite ZL. exact (live_keep_refl _ _ _).
Qed.

(** GzBW/GzDeflCallsB's [dreset_cspecA] (with [dhome] ) at the instance *)
Theorem gA_dreset_cspecA_inst : dreset_cspecA gops gaddr (fun b => zrdI b) (d_tinA dx) (d_toutA dx) dblocksI env frame
  cl_live cl_frames RT nstep cpc_of cstack_of cfk_of C phi KR.
Proof. exact gA_dreset_cspecA. Qed.

End DRstA.
