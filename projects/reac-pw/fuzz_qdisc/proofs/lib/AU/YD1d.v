(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AD1d.v (donor image sha256 7093581aab04), with its module paths changed and its addresses moved to libreac/fuzz_identity's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_identity/lib/A/AD1d.v (donor image sha256 c954b804786c), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: derived from lib/A/AD1d.v of this library by derive_y.py: module names A.Axyz -> AU.Yxyz, addresses moved from reac-pw/fuzz_qdisc's asan image to its asan-ubsan image. The Modified-by lines above describe how lib/A/AD1d.v was made and quote that file's asan-image values; the code below carries the asan-ubsan values. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the vvar/vDSO pair in the reserved ledger; the CONFIG_RSEQ-symbolic auxiliary vector; YA02's launch spine in the argument lists; the launch variables of the start-up plan (V_G, V_HW and the CONFIG_RSEQ flag); the stack strings at the top of the stack VMA (with the exec file name); the launch's free SIGPIPE disposition; the cs_ok bounds on the vvar/vDSO pair (every map free of the ledger; the pair above KHI); the start-up hand-off states made in the build per CONFIG_RSEQ flag). *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.reac_pw.fuzz_qdisc.images Require Import AsanUbsan.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YP09 YK00 YK04 YA0i YA0n YK0g YK0c YK0d YK0e YK0f YK09 YA01 YA0c YA0e YA0d YA02 YA0j.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AU Require Import YB12 YB1h YB13 YB01r.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YG00 YG01 YG0f YG0v YG0n YG0r YG0b YG0g.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AU Require Import YF0m.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YM05 YD1h.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AU Require Import YD1g YD2i.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import AX2. Import AX2B. Import AX2S. Import APC. Import APG. Import APSG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Open Scope Z_scope.
Lemma tfib_img_covered : img_covered_b TSEGS TFIB_IMG = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tfib_img_segs_b : forallb (fun sg => (fst TFIB_IMG <=? Z.of_N (seg_base sg)) && (Z.of_N (seg_base sg) + Z.of_N (seg_size sg) <=? fst TFIB_IMG + snd TFIB_IMG))%bool TSEGS = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tfib_img_segs : forall sg, In sg TSEGS -> fst TFIB_IMG <= Z.of_N (seg_base sg) /\ Z.of_N (seg_base sg) + Z.of_N (seg_size sg) <= fst TFIB_IMG + snd TFIB_IMG.
Proof.
intros sg Hsg. pose proof (proj1 (forallb_forall _ _) tfib_img_segs_b sg Hsg) as X. cbn beta in X.
apply andb_prop in X as [X1 X2]. apply Z.leb_le in X1. apply Z.leb_le in X2. exact (conj X1 X2).
Qed.
Definition AVIS13 : list (expr * expr) :=
(* 727298f3: the variable numbers below are the run's own (AU/YB01r.v's computed hand-off states),
   READ from this unit's probe (ZZQDDU_R0, build.log 193833-194059,
   the new states mapped back by the inverse of [YB01rb.vsh] next to the recorded ones): every map
   base and range matches the recorded one under vsh (+4 from 10, +6 from 391; so 391 -> 397)
   except the map at 4096 * EVar 357, which is 4096 * EVar 363 (193867 vs 193952), and the ghost
   page 4096 * EVar 358, which is 4096 * EVar 364 (194058 vs 194059).  Read, not mapped. *)
[ (epg 524, ELit 4096); (epg 507, ELit 8388608); (epg 506, ELit 1048576); (epg 430, ELit 11571200); (epg 363, ELit 4096);
(epg 296, ELit 4096); (epg 279, ELit 65536); (epg 278, ELit 4096); RINFO_P; (epg 258, ELit 3727360); (epg 113, ELit 65536); IMG_P; STK_P ].
Definition avis_chk (ch : acs) : bool :=
forallb (fun p => existsb (pair_eqb p) AVIS13 || existsb (sub_of_map p) (musl_maps ch))%bool (a_vis ch).
Definition kz_chk (ch : acs) : bool :=
(kn_zero ch (EMd M_MUL (ELit 512) (EVar 507)) 2147450880 1048576
&& kn_zero ch (EMd M_MUL (ELit 512) (EVar 506)) 2147450880 131072
(* Theorem Labs, 2026-10-29: 1442240 -> 1446400. DERIVED BY OBJECT, not by delta: identity's own GENERATED
   start-up file A/YB01.v carries 11571200 (123 times) and its shadow count 1446400 (19 times), and
   Reusable/YG0t.v carries both; **11537920 appears in NO file of the tree**. So 1446400 = 11571200/8 is
   identity's fake-stack shadow count and 1442240 = 11537920/8 is cgif's. A/YD1f.v:193 already states
   identity's pair (11571200 / 1446400), which is why YD1f failed against this file's kz_facts - the defect
   was here, not there. The difference 11571200 - 11537920 = 33280 = 8 * 0x1040 is the musl data-section
   delta again, applied to a SIZE. Found by a Theorem Labs lane's build; r-ctrl reported the same value 1446400 for
   fuzz_ctrl's YD1d/YD1e/YD1f twins. *)
&& kn_zero ch (EMd M_MUL (ELit 512) (EVar 430)) 2147450880 1446400)%bool.
Lemma tfib_holes_chkB : forallb (fun ch => avis_chk ch && kz_chk ch)%bool HS_tfib_list_all = true.
Proof. vm_compute. reflexivity. Qed.
Section f. Context {fx : YK11.FPState}.
Section g.
Variable B : asyms.
Hypothesis HB : TfibSyms B.
Variables (sp : word) (rdraw : EntryDraw) (brk : word) (inp : ProcInput).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Hfit : entry_stack_fits sp (in_argv inp) (in_envp inp).
Variable h : nat.
Variables (ch : acs) (E : env) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis Hch : HS_tfib_r (rseq_z (kb_rseq (in_kernel inp))) h = Some ch.
#[local] Notation argv := (in_argv inp).
#[local] Notation envp := (in_envp inp).
#[local] Notation uid := (in_uid inp).
#[local] Notation hw := (in_hwcap inp).
(* The invariant abstract and the input's own fields, as B/AD1g.v. *)
Variable SINV : env -> (word -> option byte) -> Prop.
#[local] Notation argH := (YA02.argH0 sp rdraw argv envp
  (in_image_fs inp) (in_stdin inp) uid (in_gid inp) hw (in_groups inp) (in_net inp)
  (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)).
#[local] Notation TOP := (YA02.TOP sp).
#[local] Notation LIM := YA02.LIMIT.
Hypothesis SINV_sp0 : forall E' M, SINV E' M -> uE E' e_sp0 = TOP + 8388608.
Hypothesis HC : cs_ok TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model.
Hypothesis HE : forall n, (n < NX0G)%nat -> ev E n = ev (YA02.E0 sp rdraw brk argv envp
  (in_image_fs inp) (in_stdin inp) uid (in_gid inp) hw (in_groups inp) (in_net inp)
  (in_nofile inp) (in_sigmask inp) (in_urandom inp) (in_tmp inp) (in_kernel inp) (in_execfn inp) (in_sigpipe_default inp)) n.
#[local] Notation MR := (Mr TFIB TOP argH E ch model FULL).
#[local] Notation HID := (hid TFIB TOP argH E ch model).
#[local] Notation u := (uE E).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation V n := (bv_unsigned (ev E n)).
#[local] Notation vm := (vm_maps (m_vmmaps model)).
Context {rc : YM05.RunCeil}.
Hypothesis Hceil : YM05.ceil_of_top (usp - stack_max_size).
#[local] Notation ly0 := (YD1g.ly0 ch E model).
#[local] Notation rdS := (YD1g.rdS sp rdraw inp ch E FULL model).
#[local] Notation HS0 := (YD1g.HS0 sp rdraw inp ch E model).
Ltac inst H := try specialize (H B); try specialize (H HB); try specialize (H sp); try specialize (H rdraw); try specialize (H brk); try specialize (H inp);
try specialize (H Hsp); try specialize (H Hva); try specialize (H Hve); try specialize (H Hfit); try specialize (H h); try specialize (H ch);
try specialize (H E); try specialize (H R); try specialize (H FULL); try specialize (H model); try specialize (H Hch);
try specialize (H SINV); try specialize (H SINV_sp0); try specialize (H HC);
try specialize (H HE); try specialize (H rc); try specialize (H Hceil).
Ltac get L := let H := fresh "L" in pose proof L as H; inst H; exact H.
#[local] Definition dm_vals := ltac:(get @YD1g.dm_vals).
#[local] Definition band_vals := ltac:(get @YD1g.band_vals).
#[local] Definition vm_shape := ltac:(get @YD1g.vm_shape).
#[local] Definition vm_bound := ltac:(get @YD1g.vm_bound).
#[local] Definition vm_In' := ltac:(get @YD1g.vm_In').
#[local] Definition vm_eq := ltac:(get @YD1g.vm_eq).
#[local] Definition vm_nth := ltac:(get @YD1g.vm_nth). #[local] Definition nth_ALLMAPS_tail := ltac:(get @YD1g.nth_ALLMAPS_tail). #[local] Definition vm_split := ltac:(get @YD1g.vm_split).
#[local] Definition extra_In := ltac:(get @YD1g.extra_In).
#[local] Definition extra_facts := ltac:(get @YD1g.extra_facts).
#[local] Definition statics_eq := ltac:(get @YD1g.statics_eq).
#[local] Definition tfib_layout_ok := ltac:(get @YD1g.tfib_layout_ok).
#[local] Definition tfib_ARm := ltac:(get @YD1g.tfib_ARm).
#[local] Definition tfib_hole_maps := ltac:(get @YD1g.tfib_hole_maps).
#[local] Definition hole_facts := ltac:(get @YD1g.hole_facts).
#[local] Definition tfib_hole_ghost := ltac:(get @YD1g.tfib_hole_ghost). #[local] Definition tfib_hole_ghostdisj := ltac:(get @YD1g.tfib_hole_ghostdisj).
#[local] Definition tfib_band_not_ghost := ltac:(get @YD1g.tfib_band_not_ghost).
#[local] Definition tfib_hole_stk := ltac:(get @YD1g.tfib_hole_stk). #[local] Definition tfib_hole_avis := ltac:(get @YD1g.tfib_hole_avis).
#[local] Definition uP := ltac:(get @YD1g.uP).   #[local] Definition uQ := ltac:(get @YD1g.uQ).   #[local] Definition uT := ltac:(get @YD1g.uT).   #[local] Definition uC := ltac:(get @YD1g.uC).
#[local] Definition uD := ltac:(get @YD1g.uD).   #[local] Definition uF := ltac:(get @YD1g.uF).   #[local] Definition uNB := ltac:(get @YD1g.uNB). #[local] Definition uSB := ltac:(get @YD1g.uSB).
#[local] Definition uGV := ltac:(get @YD1g.uGV). #[local] Definition uSp := ltac:(get @YD1g.uSp). #[local] Definition uSp1 := ltac:(get @YD1g.uSp1). #[local] Definition uTop := ltac:(get @YD1g.uTop).
#[local] Definition uS0 := ltac:(get @YD1g.uS0). #[local] Definition uTopRel := ltac:(get @YD1g.uTopRel). #[local] Definition usp_range := ltac:(get @YD1g.usp_range).
#[local] Definition ceil_le_TOP := ltac:(get @YD1g.ceil_le_TOP). #[local] Definition ceil_ge_TOP := ltac:(get @YD1g.ceil_ge_TOP). #[local] Definition ceil_of_top := ltac:(get @YD1g.ceil_of_top).
#[local] Definition HS0_sub := ltac:(get @YD1g.HS0_sub). #[local] Definition HS0_off := ltac:(get @YD1g.HS0_off). #[local] Definition RDX := ltac:(get @YD1g.RDX).
#[local] Definition sliver_hid := ltac:(get @YD1g.sliver_hid). #[local] Definition sliver_zero := ltac:(get @YD1g.sliver_zero).
#[local] Definition sliver_allowed := ltac:(get @YD1g.sliver_allowed). #[local] Definition sliver_where := ltac:(get @YD1g.sliver_where).
#[local] Definition VZ_facts := ltac:(get @YD1g.VZ_facts).
#[local] Definition Hseps := ho_seps TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC.
#[local] Ltac vin := apply vm_In'; cbn; tauto.
Lemma wiv_wzp : forall d, wiv (wzp d) = d.
Proof. intros [a b]. unfold wiv, wzp, w64. cbn [fst snd]. rewrite !Z_to_bv_bv_unsigned. reflexivity. Qed.
Lemma band_in_maps : forall a, in_band_rw a ->
(bv_unsigned (fst (dLow E)) <= a < bv_unsigned (fst (dLow E)) + bv_unsigned (snd (dLow E)))
\/ (bv_unsigned (fst (dHigh E)) <= a < bv_unsigned (fst (dHigh E)) + bv_unsigned (snd (dHigh E))).
Proof.
intros a Ha. pose proof band_vals as (VL & _ & VH). unfold wzp in VL, VH.
apply (f_equal fst) in VL as L1; apply (f_equal snd) in VL as L2. apply (f_equal fst) in VH as Y1; apply (f_equal snd) in VH as Y2.
cbn [fst snd] in L1, L2, Y1, Y2. rewrite L1, L2, Y1, Y2. unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Ha. lia.
Qed.
Lemma band_facts : forall x : word, in_band_rw (bv_unsigned x) ->
in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false /\ page_in_ranges (page_base x) (m_vm_lazy model) = true /\
in_ivs (bv_unsigned x) vm = true.
Proof.
intros x Hx. pose proof (ho_kinds TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) as K. rewrite tfib_hole_maps in K.
assert (KD : forall m, In m TFIB_TAIL12 -> am_kind m = KRWLAZY ->
bv_unsigned (fst (dmm E m)) <= bv_unsigned x < bv_unsigned (fst (dmm E m)) + bv_unsigned (snd (dmm E m)) ->
in_ivs (bv_unsigned x) (vm_noaccess (m_vmmaps model)) = false /\ page_in_ranges (page_base x) (m_vm_lazy model) = true).
{ intros m Hm Hk Hr. apply (proj1 (Forall_forall _ _) K m); [apply in_app_iff; right; apply in_app_iff; right; exact Hm | exact Hk | exact Hr]. }
assert (IN : forall d, In d vm -> bv_unsigned (fst d) <= bv_unsigned x < bv_unsigned (fst d) + bv_unsigned (snd d) -> in_ivs (bv_unsigned x) vm = true).
{ intros d Hd Hr. unfold in_ivs. apply existsb_exists. exists d. split; [exact Hd|]. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
destruct (band_in_maps (bv_unsigned x) Hx) as [R0|R0].
- destruct (KD (mk (ELit 2147446784) 268435456 KRWLAZY) ltac:(cbn; tauto) eq_refl R0) as [A1 A2]. split; [exact A1|]. split; [exact A2|]. apply (IN (dLow E)); [vin | exact R0].
- destruct (KD (mk (ELit 2201439137792) 15392894357504 KRWLAZY) ltac:(cbn; tauto) eq_refl R0) as [A1 A2]. split; [exact A1|]. split; [exact A2|]. apply (IN (dHigh E)); [vin | exact R0].
Qed.
Theorem tfib_ALedger : ALedger TSEGS ly0 init_state model.
Proof.
pose proof dm_vals as (VP & VQ & VT & VF & VNB & VSB & VLow & VHigh & VGap & VGV & VD & V292 & VC & V254 & V109).
pose proof uP as [_ HPr].
constructor.
-
intros sg Hsg. cbn [ly_img YD1g.ly0]. exact (tfib_img_segs sg Hsg).
- rewrite (ho_limit TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC). unfold ASAN_VM_LMIN, YA02.LIMIT, target_alloc_limit. apply Z.leb_le. vm_compute. reflexivity.
(* 75d69e00: twin of A/AD1d.v -- [al_reserved] is the packed two-conjunct field now. *)
- split; [|split; [|split]].
+ exact (ho_res TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC).
+ (* 727298f3: the primary window is a map ([VP]) and every map is free of the whole
     reserved ledger ([ho_mres], from [cs_ok.co_mres]), the vvar/vDSO pair included. *)
  assert (FREE : forall z, In (wiv z) (vm_maps (m_vmmaps model)) ->
    region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model))) (fst (wiv z)) (snd (wiv z)) = true).
  { intros z Hz.
    pose proof (proj1 (Forall_forall _ _) (ho_mres TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) _ Hz) as HFz.
    cbv beta in HFz.
    rewrite (ho_res TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC), YK13.region_free_app in HFz.
    apply andb_true_iff in HFz as [_ HFz]. exact HFz. }
  apply (FREE (ly_prim ly0, kPrimResvSize)). cbn [ly_prim YD1g.ly0]. unfold kPrimResvSize.
  rewrite <- VP, wiv_wzp. vin.
+ (* 727298f3: the pointer-array window misses the pair the same way: it is one of the maps
     too (libdiginet/fuzz_codec's AD1d). *)
  assert (HInQ : In (wiv (ly_Q ly0, kPtrArrayResv)) (vm_maps (m_vmmaps model))).
  { cbn [ly_Q YD1g.ly0]. change kPtrArrayResv with 8388608. rewrite <- VQ, wiv_wzp. vin. }
  pose proof (proj1 (Forall_forall _ _)
    (ho_mres TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) _ HInQ) as HFq.
  cbv beta in HFq.
  rewrite (ho_res TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC), YK13.region_free_app in HFq.
  apply andb_true_iff in HFq as [_ HFq]. exact HFq.
+ (* 727298f3: every entry of the pair starts at or above [KHI] ([cs_ok.co_vlo]). *)
  eapply Forall_impl; [|exact (ho_vlo TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC)].
  intros iv [H1 _]. unfold KHI in H1. exact H1.
-
exists [(u eP, kPrimResvSize)]. split.
+ split; [|split].
* constructor; [|constructor]. cbn [fst snd]. unfold kPrimResvSize. split; [lia|]. split; [left; reflexivity | right; left; reflexivity].
* cbn. split; [constructor | exact I].
* intros a Ha. cbn [ly_prim YD1g.ly0] in Ha. split.
-- intros _ (c & hh & _ & Hin & _). rewrite reg_init in Hin. cbn in Hin. destruct Hin.
-- intros _. constructor. unfold in_zr. cbn [fst snd]. exact Ha.
+ intros p. cbn [ly_prim YD1g.ly0]. split.
* intros [<-|[]]. unfold kPrimResvSize. cbn [fst snd]. rewrite <- VP, wiv_wzp. split; [vin|]. lia.
* intros (Hin & Hpos & Hlo & Hhi). destruct p as [pb ps]. cbn [fst snd] in *. left.
assert (HdP : In (dP E) vm) by vin.
unfold kPrimResvSize in Hhi.
assert (Hpb : bv_unsigned (w64 pb) = pb) by (unfold w64; apply u64_lit; lia).
assert (Hps : bv_unsigned (w64 ps) = ps) by (unfold w64; apply u64_lit; lia).
destruct (seps_In_disjoint vm (wiv (pb, ps)) (dP E) Hseps Hin HdP) as [E0|D].
-- apply (f_equal wzp) in E0. rewrite VP in E0. unfold wzp, wiv in E0. cbn [fst snd] in E0. rewrite Hpb, Hps in E0.
injection E0 as E1 E2. unfold kPrimResvSize. rewrite <- E1, <- E2. reflexivity.
-- exfalso. unfold iv_disjoint, wiv in D. cbn [fst snd] in D. rewrite Hpb, Hps in D.
unfold dP in D. rewrite u_fst_dm, u_snd_dm in D by lia. lia.
- cbn [ly_Q YD1g.ly0]. change kPtrArrayResv with 8388608. rewrite <- VQ, wiv_wzp. vin.
- change (wiv (kHighShadowBeg, kHighShadowEnd - kHighShadowBeg)) with (dHigh E). vin.
- intros e He. cbn in He. destruct He.
-
intros e He. unfold lazy_zones. cbn [ly_SB ly_prim ly_Q ly_C ly_extra YD1g.ly0 sec_extents init_state st_chunks flat_map]. rewrite app_nil_r.
assert (SELF : forall z, z = wzp e -> fst z <= bv_unsigned (fst e) /\ bv_unsigned (fst e) + bv_unsigned (snd e) <= fst z + snd z)
by (intros z ->; unfold wzp; cbn [fst snd]; lia).
assert (STAT : forall d, In d [dP E; dQ E; dT E; dF E; dNB E; dSB E] -> e = d ->
Exists (fun z => fst z <= bv_unsigned (fst e) /\ bv_unsigned (fst e) + bv_unsigned (snd e) <= fst z + snd z)
([(kLowShadowBeg, kLowShadowEnd - kLowShadowBeg); (kHighShadowBeg, kHighShadowEnd - kHighShadowBeg);
(kLowShadowEnd, kHighShadowBeg - kLowShadowEnd); (u eSB, kStoreBlockSize); (u eP, kPrimResvSize); (u eQ, kPtrArrayResv); (u eC, kCtxMapSize)]
++ extra E model ++ static_extents ly0)).
{ intros d Hd ->. apply Exists_exists. exists (wzp d). split; [|apply SELF; reflexivity].
apply in_app_iff. right. apply in_app_iff. right. rewrite statics_eq. apply in_app_iff. left. apply in_map. exact Hd. }
destruct (known E e) eqn:Hk.
+ unfold known in Hk. apply existsb_exists in Hk as (k & HkK & Heq). apply iv_eqb_eq in Heq. subst k.
rewrite KNOWN_eq in HkK.
destruct HkK as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]].
* apply (STAT (dP E)); [cbn; tauto | reflexivity].
* apply (STAT (dQ E)); [cbn; tauto | reflexivity].
* apply (STAT (dT E)); [cbn; tauto | reflexivity].
* apply (STAT (dF E)); [cbn; tauto | reflexivity].
* apply (STAT (dNB E)); [cbn; tauto | reflexivity].
* apply (STAT (dSB E)); [cbn; tauto | reflexivity].
* apply Exists_exists. exists (kLowShadowBeg, kLowShadowEnd - kLowShadowBeg). split; [cbn; tauto|]. apply SELF. rewrite VLow. reflexivity.
* apply Exists_exists. exists (kHighShadowBeg, kHighShadowEnd - kHighShadowBeg). split; [cbn; tauto|]. apply SELF. rewrite VHigh. reflexivity.
* apply Exists_exists. exists (kLowShadowEnd, kHighShadowBeg - kLowShadowEnd). split; [cbn; tauto|]. apply SELF. rewrite VGap. reflexivity.
* apply Exists_exists. exists (u eC, kCtxMapSize). split; [cbn; tauto|]. apply SELF. rewrite VC. reflexivity.
* apply Exists_exists. exists (wzp (dD E)). split; [|apply SELF; reflexivity].
apply in_app_iff. right. apply in_app_iff. right. rewrite statics_eq. apply in_app_iff. right. rewrite VD. cbn [In]. tauto.
+ apply Exists_exists. exists (wzp e). split; [|apply SELF; reflexivity].
apply in_app_iff. right. apply in_app_iff. left. unfold extra. apply in_map. apply List.filter_In. split; [exact He|]. rewrite Hk. reflexivity.
-
pose proof (ho_eager TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) as HEg.
pose proof hole_facts as (_ & _ & _ & _ & _ & _ & _ & _ & HEb & _).
pose proof (esec_nonneg (vm_noaccess (m_vmmaps model)) (m_vm_lazy model) (sec_extents ly0 init_state)) as EN.
replace (prim_committed init_state) with 0 by (vm_compute; reflexivity). cbn [st_sec_reserved init_state]. unfold E_BASE. lia.
-
intros z Hz. unfold perm_maps in Hz. cbn [ly_T ly_F ly_NB ly_SB ly_C ly_D ly_extra YD1g.ly0] in Hz.
apply in_app_iff in Hz as [Hz|Hz].
+ destruct Hz as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
* change kThreadObjSize with 4096. rewrite <- VT, wiv_wzp. vin.
* change kFakeStackSize with 11571200. rewrite <- VF, wiv_wzp. vin.
* change kNodesBlockSize with 1048576. rewrite <- VNB, wiv_wzp. vin.
* change kStoreBlockSize with 8388608. rewrite <- VSB, wiv_wzp. vin.
* change kCtxMapSize with 65536. rewrite <- VC, wiv_wzp. vin.
* rewrite <- VD, wiv_wzp. vin.
+ destruct (extra_In z Hz) as (iv & -> & Hiv & _). rewrite wiv_wzp. exact Hiv.
-
intros z Hz. unfold band_maps in Hz.
destruct Hz as [<-|[<-|[<-|[]]]].
+ pose proof band_vals as (VL & _ & _). rewrite <- VL at 1. hnf.
change (wiv (kLowShadowBeg, kLowShadowEnd - kLowShadowBeg)) with (dLow E). vin.
+ change (wiv (kLowShadowEnd, kHighShadowBeg - kLowShadowEnd)) with (dGap E). vin.
+ change (wiv (kHighShadowBeg, kHighShadowEnd - kHighShadowBeg)) with (dHigh E). vin.
-   intros e z He _. cbn in He. destruct He.
-   rewrite (ho_top TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC). unfold YA02.TOP. exact ceil_of_top.
-   cbn [ly_img YD1g.ly0]. exact (img_covered_b_ok TSEGS TFIB_IMG tfib_img_covered).
-
apply YG0g.shna_of_uncovered.
+ intros q Hq. exact (proj1 (Forall_forall _ _) (ho_napos TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) q Hq).
+ intros x Hx.
assert (Hx64 : 0 <= x < 2 ^ 64) by (unfold kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Hx; lia).
pose proof (band_facts (Z_to_bv 64 x)) as BF. rewrite Z_to_bv_unsigned, bv_wrap_small in BF by (change (bv_modulus 64) with (2 ^ 64); lia).
exact (proj1 (BF Hx)).
Qed.
Definition W0 : world TSEGS := YD2i.W1 sp rdraw inp Hsp Hva ch E model.
Lemma W0_H : w_H W0 = YD2i.H1 sp rdraw inp ch E model.   Proof. reflexivity. Qed.
Lemma W0_A : w_A W0 = allowA TFIB E ch.   Proof. reflexivity. Qed.
(* 727298f3: the shared YD2i form's [AI_main] reads the launch facts (its stack layout lemmas take
   [valid_launch] and [entry_launch_ok_va] at the entry's mmap base), so this lemma takes them too.
   Nothing uses [tfib_AI]; the other lemmas of this Section do not read these three. *)
Variable mbase : word.
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rdraw) inp.
Theorem tfib_AI : AI TSEGS (w_H W0) (w_A W0) model.
Proof. exact (@YD2i.AI_main sp rdraw brk mbase inp Hsp Hva Hve Hvl Hlau ch E R FULL model SINV HC sliver_allowed). Qed.
Lemma H1_sub_HS0 : hsub (YD2i.H1 sp rdraw inp ch E model) HS0.
Proof.
intros a Ha. unfold YD2i.H1 in Ha. unfold YD1g.HS0.
apply andb_prop in Ha as [Ha Hs]. apply andb_prop in Ha as [Hh _]. rewrite Hh, Hs. reflexivity.
Qed.
Lemma rdW_ext : rd_ext rdS (aview TSEGS (w_H W0) FULL).
Proof. rewrite W0_H. unfold YD1g.rdS. apply YG0n.aview_ext; [exact HS0_off | exact H1_sub_HS0]. Qed.
Lemma tfib_abudget : abudget_ok TSEGS ly0 init_state W0.
Proof.
split; [| apply asecA_nil; reflexivity].
rewrite W0_A. unfold abudget, A_BASE, sec_hulls. cbn [st_nev init_state sec_live_bytes st_chunks st_secs fold_right]  .
pose proof (ho_abytes TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC) as HA.
pose proof hole_facts as (_ & _ & _ & _ & _ & _ & _ & HAb & _). lia.
Qed.
Lemma tfib_amwf : amwf model.
Proof.
split.
- apply (proj2 (amwf_MWF model)). split.
+ exact (ho_wf TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC).
+ exact Hseps.
-   intros q Hq. exact (proj1 (vm_bound q Hq)).
Qed.
Lemma band_not_ghost : forall a, in_band_rw a -> in_ghost E ch a = false.
Proof.
intros a Ha. unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Ha.
apply tfib_band_not_ghost. lia.
Qed.
Lemma band_hidden_zero : forall a : word, in_band_rw (bv_unsigned a) -> HID a = true -> FULL a = Some (Z_to_bv 8 0).
Proof.
intros a Ha Hh. destruct (band_facts a Ha) as (Hna & Hlz & Hm).
exact (ho_zero TSEGS TFIB LIM TOP SINV argH (in_fs inp) E ch R FULL model HC a Hh Hm Hna Hlz (band_not_ghost _ Ha)).
Qed.
Lemma MR_full : forall (a : word) b, MR a = Some b -> FULL a = Some b.
Proof. intros a b H. unfold Mr, mrestrict in H. destruct (HID a); [discriminate H | exact H]. Qed.
Lemma CHKB : avis_chk ch = true /\ kz_chk ch = true.
Proof.
pose proof (proj1 (forallb_forall _ _) tfib_holes_chkB ch (HS_tfib_r_In _ h ch Hch)) as H. cbn beta in H.
apply andb_prop in H as [H1 H2]. exact (conj H1 H2).
Qed.
Lemma avis_cases : forall p, In p (a_vis ch) -> In p AVIS13 \/ exists m, In m (musl_maps ch) /\ sub_of_map p m = true.
Proof.
intros p Hp. pose proof (proj1 (forallb_forall _ _) (proj1 CHKB) p Hp) as H. cbn beta in H. apply orb_prop in H as [H|H].
- left. apply existsb_exists in H as (q & Hq & He). apply pair_eqb_eq in He. subst q. exact Hq.
- right. apply existsb_exists in H as (m & Hm & Hs). exists m. exact (conj Hm Hs).
Qed.
Lemma kz_facts : kn_zero ch (EMd M_MUL (ELit 512) (EVar 507)) 2147450880 1048576 = true
/\ kn_zero ch (EMd M_MUL (ELit 512) (EVar 506)) 2147450880 131072 = true
/\ kn_zero ch (EMd M_MUL (ELit 512) (EVar 430)) 2147450880 1446400 = true.  (* 1442240 -> 1446400, see :40 *)
Proof.
pose proof (proj2 CHKB) as H. unfold kz_chk in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. exact (conj H1 (conj H2 H3)).
Qed.
Lemma musl_extra : forall m, In m (musl_maps ch) -> In (wzp (dmm E m)) (extra E model).
Proof.
intros m Hm. pose proof hole_facts as (_ & _ & MOK & _).
destruct (musl_map_sound ch m (proj1 (Forall_forall _ _) MOK m Hm)) as (v & n & o & Hb & Hl & Hn & Hr & Ho).
apply In_nth_error in Hm as (j & Hj).
assert (Hjl : (j < length (musl_maps ch))%nat) by (apply (proj1 (nth_error_Some _ _)); rewrite Hj; discriminate).
assert (HA : nth_error (ALLMAPS ch) (3 + j) = Some m).
{ unfold ALLMAPS. rewrite nth_error_app2 by (cbn; lia). change (length TFIB_HEAD3) with 3%nat.
rewrite nth_error_app1 by lia. replace (3 + j - 3)%nat with j by lia. exact Hj. }
pose proof (vm_nth _ _ HA) as Hvm.
unfold extra. apply in_map. apply List.filter_In. split; [exact (nth_error_In _ _ Hvm)|].
destruct (known E (dmm E m)) eqn:Hk; [|reflexivity]. exfalso.
unfold known in Hk. apply existsb_exists in Hk as (k & HkK & Heq). apply iv_eqb_eq in Heq.
assert (LEN : bv_unsigned (snd (dmm E m)) = n) by (unfold dmm, amap_den; cbn [snd]; rewrite Hl; cbn [edenot]; apply u64_lit; lia).
pose proof dm_vals as (VP & VQ & VT & VF & VNB & VSB & VLow & VHigh & VGap & VGV & VD & V292 & VC & V254 & V109).
assert (LENK : forall d z, wzp d = z -> bv_unsigned (snd d) = snd z) by (intros d z <-; reflexivity).
rewrite KNOWN_eq in HkK.
assert (POS : forall i d, nth_error TFIB_TAIL12 i = Some (match i with 4%nat => mk eT 4096 KRW | _ => mk eD 4096 KRW end) -> (i = 4 \/ i = 1)%nat ->
dmm E m = d -> nth_error vm (3 + length (musl_maps ch) + i) = Some d -> False).
{ intros i d _ _ Ed Hi. pose proof (seps_pair _ Hseps (3 + j) (3 + length (musl_maps ch) + i) _ _ ltac:(lia) Hvm Hi) as D.
rewrite Ed in D. unfold iv_disjoint in D. pose proof (vm_bound d (nth_error_In _ _ Hi)) as (P0 & _). lia. }
destruct HkK as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]];
try (pose proof (LENK _ _ VP); pose proof (LENK _ _ VQ); pose proof (LENK _ _ VF); pose proof (LENK _ _ VNB); pose proof (LENK _ _ VSB);
pose proof (LENK _ _ VLow); pose proof (LENK _ _ VHigh); pose proof (LENK _ _ VGap); pose proof (LENK _ _ VC);
cbn [snd] in *; rewrite Heq in LEN; lia).
-   apply (POS 4%nat (dT E) eq_refl ltac:(lia) Heq). exact (vm_nth _ _ (nth_ALLMAPS_tail 4 _ eq_refl)).
-   apply (POS 1%nat (dD E) eq_refl ltac:(lia) Heq). exact (vm_nth _ _ (nth_ALLMAPS_tail 1 _ eq_refl)).
Qed.
End g.
End f.
