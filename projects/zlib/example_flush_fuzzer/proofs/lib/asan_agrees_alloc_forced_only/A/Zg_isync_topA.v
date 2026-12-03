(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync ZApiInst ZSyncInst ZSyncRel
  ZSyncStep ZSyncStep2 ZSyncStep3 RefInflateSafeD RefInflateSafeS2 RefInflateSafeTY RefInflateEqD RefInflateEqS RefInflateEqU.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_infl_defsA Z_zriA Z_zriAF Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_ifaceA Zg_isync_defsA Zg_isync_pureA Zg_isync_chkA Zg_isync_cmtA Zg_iresetGA Zg_isync_rstA
  Zg_isync_epiA Zg_isync_fitA Zg_isync_midA Zg_isync_rstcA Zg_isync_epicA Zg_isync_headA Zg_isync_exitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the input window of the call: the next ain bytes of c after total_in *)
Lemma isy_window : forall (m : mem) C (l : list Z) ti ain,
  bytes_at asegs m C (to_bytes l) -> Forall (fun c => 0 <= c < 256) l -> 0 <= ti -> 0 <= ain -> ti + ain <= zlength l ->
  bytes_at asegs m (C + ti) (to_bytes (zfirstn ain (zskipn ti l)))
  /\ Z.of_nat (length (zfirstn ain (zskipn ti l))) = ain
  /\ Forall (fun c => 0 <= c < 256) (zfirstn ain (zskipn ti l)).
Proof.
  intros m C l ti ain BY RNG T0 A0 TL. unfold zfirstn, zskipn, zlength, to_bytes in *.
  assert (LEN : length (firstn (Z.to_nat ain) (skipn (Z.to_nat ti) l)) = Z.to_nat ain).
  { first [rewrite firstn_length | rewrite length_firstn]. first [rewrite skipn_length | rewrite length_skipn]. lia. }
  split; [| split; [rewrite LEN; lia|]].
  - rewrite <- (firstn_skipn (Z.to_nat ti) l) in BY. rewrite map_app in BY.
    apply (proj1 (bytes_at_app asegs m C _ _)) in BY. destruct BY as [_ BY].
    rewrite length_map in BY. first [rewrite firstn_length in BY | rewrite length_firstn in BY].
    replace (Z.of_nat (Nat.min (Z.to_nat ti) (length l))) with ti in BY by lia.
    rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat ti) l)) in BY. rewrite map_app in BY.
    apply (proj1 (bytes_at_app asegs m (C + ti) _ _)) in BY. exact (proj1 BY).
  - rewrite <- (firstn_skipn (Z.to_nat ti) l) in RNG. apply Forall_app in RNG. destruct RNG as [_ R2].
    rewrite <- (firstn_skipn (Z.to_nat ain) (skipn (Z.to_nat ti) l)) in R2. apply Forall_app in R2. exact (proj1 R2).
Qed.

Lemma isy_wint_m5 : wint Z_BUF_ERROR = wz (-5). Proof. unfold wint. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma isy_wint_m3 : wint Z_DATA_ERROR = wz (-3). Proof. unfold wint. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma isy_wint_0 : wint Z_OK = wz 0. Proof. unfold wint. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma isy_wrap64 : forall v, 0 <= v < 2^64 -> wrap64 v = v.
Proof. intros v H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). apply land_ones64. exact H. Qed.

Lemma isy_enter_keep : forall s, is_mode s <> SYNC ->
  is_flags (sync_enter s) = is_flags s /\ is_reqwrap (sync_enter s) = is_reqwrap s
  /\ is_sane (sync_enter s) = is_sane s /\ is_back (sync_enter s) = is_back s /\ is_was (sync_enter s) = is_was s
  /\ is_mode (sync_enter s) = SYNC.
Proof.
  intros s NS. rewrite (sync_enter_form s NS). destruct (enter_hb (is_hold s) (is_bits s)) as [[h b] g].
  destruct s. repeat split; reflexivity.
Qed.

(** the state's tail cells do not see W6's writes (stated on a destructed state: the unifier does not compare the
    nested setter terms in time, build f55) *)
Lemma isy_rst_st_T : forall s fl pad, isT_cells (isy_rst_st s fl) pad = isT_cells s pad.
Proof. intros s fl pad. destruct s. reflexivity. Qed.

Section TOPF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (C cl : Z) (w : option Z) (base : list (Z * Z)) (comprc : list Z) (x : istream) (ain no ao : Z) (p1 p2 : list byte) (lo : Z).
Variables (L0 : ilay) (sa : inflate_state) (f : Z) (k : nat) (dt resv : word) (p3 pad : list byte).

Notation S := (il_S L0).
Notation As := (il_As L0).
Notation z := (iz_z x).
Notation sm := (iz_s x).
Notation ti := (zs_total_in (iz_z x)).
Notation to := (zs_total_out (iz_z x)).
Notation zc := (zi_zcall comprc x ain 0).
Notation usp := (bv_unsigned sp).
Notation AC := (aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)).
Notation PXp := (fun y : Z => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) y
                              /\ outside [(il_S L0, il_S L0 + 112); (il_As L0, il_As L0 + 168); (il_As L0 + 7160, il_As L0 + 7176)] y).

Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis PUB : rw_cells asegs m S (zs_pub (C + ti) ain ti no ao to p1 p2).
Hypothesis ECH : i_chunks w As = ichunks L0 sa.
Hypothesis ZQ : rw_cells asegs m (S + 48) (izs_priv_cells haII L0 (zs_msg z) (zs_adler z) dt p3 resv).
Hypothesis ST : IST haII asegs m L0 sa.
Hypothesis GT : rw_cells asegs m (As + 7160) (isT_cells sa pad).
Hypothesis HIREL : ICALLF sa sm.
Hypothesis HATY : ATY sa.
Hypothesis HPQ : PATIqF sa.
Hypothesis LVE : rt_live RT Σ = i_chunks w As ++ base.
Hypothesis S8 : S mod 8 = 0.
Hypothesis INsf : In (f, k) (rt_frames RT Σ).
Hypothesis SF1 : f <= S.
Hypothesis SF2 : S + 112 <= f + fs_size k - 8.
Hypothesis ACCS : acc asegs m S 112.
Hypothesis ENV : za_env RT Σ m sp lo.
Hypothesis CBYT : bytes_at asegs m C (to_bytes comprc).
Hypothesis CRNG : Forall (fun c => 0 <= c < 256) comprc.
Hypothesis LCL : zlength comprc = cl.
Hypothesis C0 : 0 < C.
Hypothesis INC : in_chunk base C cl.
Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti + ain <= cl /\ ain < 2^31.
Hypothesis F0 : is_flags sm = 0.
Hypothesis ND : is_mode sm <> DICT.
Hypothesis NM : is_mode sm <> MEM.
Hypothesis B40 : is_bits sm < 40.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZA_STACK in *; lia.

(** the facts of the entry state, unpacked once *)
Record isy_entry : Prop := mkIE {
  ie_HA : ART RT Σ m; ie_MI : mem_inv asegs m; ie_STK : stk asegs m lo usp;
  ie_LOW : rt_sp0 RT Σ - STACK_WIN <= lo; ie_LOZ : lo + 0x20000 <= usp; ie_USPH : usp + 16 <= 2^47; ie_USP16 : usp mod 16 = 0;
  ie_LOS : 0x7fff7f800000 <= lo;
  ie_LAY : ilay_okA haII L0 sa; ie_GA : rw_cells asegs m As (isA_cells haII L0 sa);
  ie_MR : HEAD <= is_mode sa <= MEM; ie_NS : is_mode sa <> SYNC; ie_Fa : is_flags sa = 0;
  ie_BR : 0 <= is_bits sa < 40; ie_HR : 0 <= is_hold sa < 2^64;
  ie_WB : is_wbits sa = 15; ie_RW : is_reqwrap sa = 5; ie_RB : is_reqbits sa = 15;
  ie_INAs : In (As, 7176) (rt_live RT Σ);
  ie_INC : exists q l, In (q, l) (rt_live RT Σ) /\ q <= C + ti /\ C + ti + ain <= q + l;
  ie_NIA : C + ti + ain <= As \/ As + 7176 <= C + ti;
  ie_AsLO : As + 7176 <= lo; ie_SLO : S + 112 <= lo; ie_NILO : C + ti + ain <= lo;
  ie_ZSH : zsh asegs m S 14;
  ie_CELLS : rw_cells asegs m S (zs_pub (C + ti) ain ti no ao to p1 p2 ++ izs_priv_cells haII L0 (zs_msg z) (zs_adler z) dt p3 resv)
}.

Lemma isy_entry_ok : isy_entry.
Proof using All.
  destruct ENV as (HA0 & MI0 & STK0 & LOW & LOZ & USPH & USP16 & USP0 & FRZ).
  destruct ST as [GA _ _ _ _ _ _ LAY]. unfold isA in GA.
  destruct HIREL as (HQ & HU & I1 & I2 & ERW & ERB).
  pose proof HQ as HQ1. unfold IEQ in HQ1. cbv zeta in HQ1.
  destruct HQ1 as ((Qmode & Qlast & Qwrap & Qhavedict & Qflags & Qdmax & Qtotal & Qhead & Qwbits & Qwsize & Qwhave & Qwnext
                   & Qwblk & Qhold & Qbits & _) & _).
  destruct HPQ as (PW & PB & PH & PF & PG & PL & PD & PWin & PRW & PRB).
  destruct I1 as (_ & [HB1 HB2] & HM). pose proof (MF_mode_range _ _ _ _ HM) as MR.
  destruct RTI as (T0 & A0 & TA & AH).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW. unfold STACK_WIN in LOW.
  pose proof (ilayA_ranges haII L0 sa LAY) as ((As0 & As16 & AsH) & (S0 & S8' & SH & STOP) & _).
  assert (INAs : In (As, 7176) (rt_live RT Σ)).
  { rewrite LVE. apply in_or_app. left. unfold i_chunks. apply in_or_app. right. left. reflexivity. }
  destruct INC as (pc & kc & INb & PC1 & PC2).
  assert (INpc : In (pc, kc) (rt_live RT Σ)) by (rewrite LVE; apply in_or_app; right; exact INb).
  pose proof (af_live_range RT AF Σ m As 7176 HA0 INAs) as (_ & LR1 & _).
  pose proof (af_live_range RT AF Σ m pc kc HA0 INpc) as (_ & LR2 & _).
  pose proof (af_frames_range RT AF Σ m f k HA0 INsf) as (_ & FR2 & _).
  unfold STACK_WIN in LR1, LR2, FR2.
  assert (DJ : As + 7176 <= pc \/ pc + kc <= As).
  { apply (af_live_disj RT AF Σ m As 7176 pc kc (match w with Some Aw => [(Aw, z_wsize za)] | None => [] end) base HA0).
    - rewrite LVE. unfold i_chunks. rewrite <- app_assoc. reflexivity.
    - apply in_or_app. right. exact INb. }
  unfold ZA_STACK in LOZ. unfold USTACK_TOP in USPH.
  constructor.
  - exact HA0.
  - exact MI0.
  - exact STK0.
  - unfold STACK_WIN. exact LOW.
  - lia.
  - lia.
  - exact USP16.
  - lia.
  - exact LAY.
  - exact GA.
  - exact MR.
  - unfold HEAD, MEM, SYNC in *. lia.
  - rewrite <- Qflags. exact F0.
  - lia.
  - split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 HB2)|]. apply Z.pow_le_mono_r; lia.
  - exact PB.
  - exact PRW.
  - exact PRB.
  - exact INAs.
  - exists pc, kc. split; [exact INpc|]. lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - apply (zsh_of_acc m S 14 S8 ltac:(lia) ltac:(lia)). exact ACCS.
  - apply (proj2 (rw_cells_app m S (zs_pub (C + ti) ain ti no ao to p1 p2) _)). split; [exact PUB| exact ZQ].
Qed.

(** the model side: the machine state's result and the statement's zi_sync *)
Lemma isy_zi_sync :
  zi_sync comprc x ain = (mkIZ (fst (inflateSync_p sm zc)) (zr_strm (snd (inflateSync_p sa zc))),
                          zlength (zc_input zc) - zr_consumed (snd (inflateSync_p sa zc)), zr_rc (snd (inflateSync_p sa zc))).
Proof using All.
  destruct (sync_rel_step sa x comprc ain HIREL HPQ HATY F0 ND NM) as [RZ _]. cbv zeta in RZ.
  unfold zi_sync. cbv zeta. rewrite RZ. destruct (inflateSync_p sm zc) as [s' zr]. reflexivity.
Qed.

(** every exit: from X with the machine-side result (sA', zr) of the model on sa, to the statement's post *)
Lemma isy_fin : forall (T : TSet) (Σ1 : rts RT) (Fr : Z) (sA' : inflate_state) (zr : ZRet) (mX : mem) (rcw : word)
    (x1 x2 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word) Fx fcx cf,
  (forall cf', (exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(is', ai', rc) := zi_sync comprc x ain in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ rw_cells asegs m' S (zs_pub (C + zs_total_in (iz_z is')) ai' (zs_total_in (iz_z is')) no ao (zs_total_out (iz_z is')) p1' p2')
         /\ (rc = Z_OK -> zr_iAF m' S (i_chunks w As) is')) cf'
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - 1 <= rt_credit RT Σ') -> rz asegs cf' T) ->
  rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ -> rt_live RT Σ1 = rt_live RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ - 1 ->
  inflateSync_p sa zc = (sA', zr) ->
  ART RT Σ1 mX -> mem_inv asegs mX -> wmono asegs m mX ->
  rw_cells asegs mX (shad Fr) ifake_sh -> rw_cells asegs mX Fr [C8 (wz ISY_MAGIC); C8 (wz ISY_DESCR); C8 (wz ISY_ENTRY)] ->
  rw_cells asegs mX (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  agree_on PXp m mX ->
  rcw = wint (zr_rc zr) ->
  rw_cells asegs mX S (zs_pub (C + zs_total_in (zr_strm zr)) (ain - zr_consumed zr) (zs_total_in (zr_strm zr)) no ao (zs_total_out (zr_strm zr)) p1 p2) ->
  (zr_rc zr = Z_OK -> forall m3, agree_on AC mX m3 -> IREPq haII asegs m3 L0 sA' (zr_strm zr)) ->
  ASTA RT Σ1 PMc (eq (MS (mkR x1 x2 gp (wz TP_A) x5 x6 x7 (wz usp) x9 (wz Fr) rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                              (wz Fr) (wz (shad Fr)) x26 x27 x28 x29 x30 x31)
                         Fx (wz ISY_X) fcx None mX (seg_rom asegs))) cf ->
  rz asegs cf T.
Proof using All.
  intros T Σ1 Fr sA' zr mX rcw x1 x2 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 Fx fcx cf
         Hk FRS1 LV1 SP1 CR1 EZR HAX MIX WMX SHF HDR SAV AGP ERC PUBX HOK Hcf.
  destruct isy_entry_ok as [HA0 MI0 STK0 LOW LOZ USPH USP16 LOS LAY GA MR NS Fa BR HR WB RW RB INAs INCx NIA AsLO SLO NILO ZSH0 CELLS0].
  destruct RTI as (T0 & A0 & TA & AH).
  assert (ESP : wz usp = sp) by (rewrite Z_to_bv_bv_unsigned; reflexivity).
  assert (ZLI : zlength (zc_input zc) = ain).
  { unfold zi_zcall. cbn [zc_input]. unfold zlength.
    exact (proj1 (proj2 (isy_window m C comprc ti ain CBYT CRNG T0 A0 ltac:(rewrite LCL; exact TA)))). }
  eapply (cps_realizes asegs _ _ T cf).
  { exact (isy_exit_cps RT AF PMc MST Σ Σ1 usp lo Fr (wz ISY_MAGIC) (wz ISY_DESCR) (wz ISY_ENTRY) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             x1 x2 gp (wz TP_A) x5 x6 x7 x9 rcw x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 Fx fcx m mX
             FRS1 LV1 SP1 HAX MIX WMX STK0 LOW LOS ltac:(lia) USPH SHF HDR SAV). }
  { exact Hcf. }
  intros cf2 (Σ2 & Hc2 & FRS2 & LV2 & SP2 & CR2).
  apply Hk. exists Σ2, p1, p2. rewrite isy_zi_sync. rewrite EZR. cbn [fst snd]. rewrite ZLI.
  split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| lia]]]].
  apply (ASTA_conseq RT Σ2 _ _ _ cf2 Hc2). intros ms (m3 & RS & RA & AGX).
  exists m3.
  split; [rewrite ESP, ERC in RS; exact RS|].
  split; [exact RA|].
  split.
  { intros a HC HO. rewrite (AGX a HC). apply AGP. split; [exact HC|].
    unfold ZS_SIZEOF, i_chunks in HO. change (z_isize za) with 7176 in HO.
    destruct w; cbn [app map fst snd outside] in HO; cbn [outside]; repeat split; lia. }
  split.
  { apply (rw_cells_agree_nw asegs mX m3 _ _ PUBX). eapply agree_sub; [exact AGX|]. intros y Hy.
    unfold zs_pub in Hy. cbn [cells_size csize Nat.add] in Hy. right; right; right; left. exists f, k. split; [exact INsf| lia]. }
  intros OK. unfold zr_iAF. exists L0, sA'.
  destruct (sync_rel_step sa x comprc ain HIREL HPQ HATY F0 ND NM) as [RZ ROK]. cbv zeta in RZ, ROK.
  rewrite EZR in RZ, ROK. cbn [fst snd] in RZ, ROK.
  destruct (ROK ltac:(rewrite <- RZ; exact OK)) as (IC' & PT' & TY').
  assert (EP : inflateSync_p sa zc = sync_pure sa zc).
  { apply inflateSync_p_pure; [apply INV_check; destruct HIREL as (_ & _ & I1 & _); exact I1| lia| lia]. }
  assert (OK1 : zr_rc (snd (sync_pure sa zc)) = Z_OK) by (rewrite <- EP, EZR; exact OK).
  pose proof (sync_pure_ok_post sa zc NS OK1) as POST. cbv zeta in POST. rewrite <- EP, EZR in POST. cbn [fst] in POST.
  destruct POST as (Am & Aw & Af & Al & Ahd & Ahe & Awb & Aws & Awh & Awn & Awi & Abk & _).
  split; [unfold ichunks in *; rewrite Abk; exact ECH|].
  split; [reflexivity|].
  split; [exact (HOK OK m3 AGX)|].
  split; [exact IC'|]. split; [exact TY'| exact PT'].
Qed.

(** the chain, for the unpacked entry facts *)
Lemma isy_top : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateSync m)))
    (fun cf => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(is', ai', rc) := zi_sync comprc x ain in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ rw_cells asegs m' S (zs_pub (C + zs_total_in (iz_z is')) ai' (zs_total_in (iz_z is')) no ao (zs_total_out (iz_z is')) p1' p2')
         /\ (rc = Z_OK -> zr_iAF m' S (i_chunks w As) is')) cf
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - 1 <= rt_credit RT Σ').
Proof using All.
  intros. intros T c Hc Hk.
  destruct isy_entry_ok as [HA0 MI0 STK0 LOW LOZ USPH USP16 LOS LAY GA MR NS Fa BR HR WB RW RB INAs INCx NIA AsLO SLO NILO ZSH0 CELLS0].
  destruct RTI as (T0 & A0 & TA & AH).
  assert (ESP : wz usp = sp) by (rewrite Z_to_bv_bv_unsigned; reflexivity).
  rewrite <- ESP in Hc.
  assert (EP : inflateSync_p sa zc = sync_pure sa zc).
  { apply inflateSync_p_pure; [apply INV_check; destruct HIREL as (_ & _ & I1 & _); exact I1| lia| lia]. }
  pose proof (isy_pure_cases sa zc NS Fa) as CASES. cbv zeta in CASES. destruct CASES as [CB CD].
  destruct (isy_window m C comprc ti ain CBYT CRNG T0 A0 ltac:(rewrite LCL; exact TA)) as (BYW & LENW & RNGW).
  assert (ZLI : zlength (zc_input zc) = ain) by (unfold zi_zcall; cbn [zc_input]; unfold zlength; exact LENW).
  (* G1: the head *)
  eapply (cps_realizes asegs _ _ T c).
  { exact (isy_head_cps RT AF SM0 PMc FDO MST Σ usp lo f k L0 sa (C + ti) ain ti no ao to (zs_msg z) (zs_adler z) p1 p2 p3 dt resv
             ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             HA0 MI0 STK0 LOS ltac:(lia) USPH USP16 LOW FRMAX CRED LAY ltac:(unfold HEAD, MEM, SYNC in *; lia) ltac:(lia) ltac:(lia)
             INAs INsf SF1 SF2 CELLS0 ZSH0 GA). }
  { exact Hc. }
  intros cf1 (Σ1 & spb & Fr & Hc1 & HSPB & SPB32 & FRS1 & LV1 & SP1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m4 & hb & j24 & j32 & j40 & j48 & j56 & j64 & j72 & j80 & j88 & w0 & w1 & w2 & e7 & w3 & w4 & w5 & w6 & y12 & y13 & F2 & fc2
                                                   & ALT & ART4 & MI4 & WM4 & STK4 & SAV4 & SL4 & HDR4 & HBUF4 & SHF4 & AG4) & Hc1'). clear Hc1.
  assert (AGP4 : agree_on PXp m m4) by (eapply agree_sub; [exact AG4|]; intros y [Hy _]; exact Hy).
  assert (ACs : forall y, S <= y < S + 112 -> AC y).
  { intros y Hy. right; right; right; left. exists f, k. split; [exact INsf| lia]. }
  destruct ALT as [(NB & ->)|(E0 & B8 & ->)].
  2: { (* the exit with Z_BUF_ERROR *)
    assert (EZR : inflateSync_p sa zc = (sa, mkZRet 0 [] z Z_BUF_ERROR)).
    { rewrite EP. apply CB. rewrite ZLI. apply andb_true_intro. split; [apply Z.eqb_eq; lia| apply Z.ltb_lt; lia]. }
    unfold isy_chk_regs in Hc1'. cbv zeta in Hc1'.
    eapply (isy_fin T Σ1 Fr sa (mkZRet 0 [] z Z_BUF_ERROR) m4 (wz (-5)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 cf1
              Hk FRS1 LV1 SP1 CR1 EZR ART4 MI4 WM4 SHF4 HDR4 SAV4 AGP4).
    4: exact Hc1'.
    - cbn [zr_rc]. symmetry. exact isy_wint_m5.
    - cbn [zr_strm zr_consumed]. replace (ain - 0) with ain by lia.
      apply (rw_cells_agree_nw asegs m m4 _ _ PUB). eapply agree_sub; [exact AG4|]. intros y Hy.
      unfold zs_pub in Hy. cbn [cells_size csize Nat.add] in Hy. apply ACs. lia.
    - cbn [zr_rc]. intros E. unfold Z_BUF_ERROR, Z_OK in E. discriminate E. }
  (* the cut B: the facts of the runtime state with the fake frame *)
  assert (INF : In (Fr, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  assert (INAs1 : In (As, 7176) (rt_live RT Σ1)) by (rewrite LV1; exact INAs).
  assert (INf1 : In (f, k) (rt_frames RT Σ1)) by (rewrite FRS1; right; exact INsf).
  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  pose proof (af_frames_range RT AF Σ1 m4 Fr 0 ART4 INF) as (_ & FR1' & _ & FRA). change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
  pose proof (af_frames_align RT AF Σ1 m4 Fr 0 ART4 INF) as (F64 & FSEG).
  pose proof (af_frames_hi RT AF Σ1 m4 Fr 0 ART4 INF) as FPL. change (fs_size 0) with 64 in FPL.
  pose proof (af_fshadow_apart RT AF Σ1 m4 Fr 0 ART4 INF) as (FSA & FSF). change (fs_size 0) with 64 in FSA, FSF.
  rewrite (shad_add Fr 64) in FSA, FSF by lia. change (64 / 8) with 8 in FSA, FSF.
  assert (Hin1 : In (f, k) ([] ++ rt_frames RT Σ)) by exact INsf.
  pose proof (af_frames_disj RT AF Σ1 m4 Fr 0 f k [] (rt_frames RT Σ) ART4 ltac:(rewrite FRS1; reflexivity) Hin1) as DFf. change (fs_size 0) with 64 in DFf.
  pose proof (FSF f k INf1) as SHf.
  pose proof (FRA _ _ INAs1) as APA0. pose proof (FSA _ _ INAs1) as SHA0.
  destruct INCx as (q & l & INq & Q1 & Q2).
  assert (INq1 : In (q, l) (rt_live RT Σ1)) by (rewrite LV1; exact INq).
  pose proof (FRA _ _ INq1) as NIF0.
  pose proof (fs_size_nonneg k) as FSN.
  pose proof (ilayA_ranges haII L0 sa LAY) as ((As0 & As16 & AsH) & (S0 & S8' & SH & STOP) & _).
  assert (ACL : forall y, AC y -> usp <= y \/ y < lo).
  { intros y Hy. exact (aclient_low' RT AF Σ m _ _ usp lo y HA0 LOW (fun e H => H) (fun e H => H) Hy). }
  unfold STACK_WIN in LOW, FR1'. unfold SEGTOP_A in FSEG.
  pose proof (shad_range Fr ltac:(lia)) as SRF. pose proof (shad_range S ltac:(lia)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
  assert (ACsh : forall y, shad S <= y < shad S + 14 -> AC y).
  { intros y Hy. do 4 right. exists f, k. split; [exact INsf|].
    pose proof (shad_mono f S SF1) as M1. pose proof (shad_mono (S + 112) (f + fs_size k) ltac:(lia)) as M2.
    rewrite (shad_add S 112) in M2 by lia. change (112 / 8) with 14 in M2. lia. }
  assert (ACst : forall y, As <= y < As + 7176 -> AC y).
  { intros y Hy. right; right; left. exists As, 7176. split; [exact INAs| exact Hy]. }
  assert (ACq : forall y, q <= y < q + l -> AC y).
  { intros y Hy. right; right; left. exists q, l. split; [exact INq| exact Hy]. }
  assert (CELLS4 : rw_cells asegs m4 S (zs_pub (C + ti) ain ti no ao to p1 p2 ++ izs_priv_cells haII L0 (zs_msg z) (zs_adler z) dt p3 resv)).
  { apply (rw_cells_agree_nw asegs m m4 _ _ CELLS0). eapply agree_sub; [exact AG4|]. intros y Hy. apply ACs.
    unfold zs_pub, izs_priv_cells in Hy. cbn [app cells_size csize Nat.add] in Hy. lia. }
  assert (ZS4 : zsh asegs m4 S 14).
  { apply (zsh_agree asegs m m4 _ _ ZSH0). intros y Hy. apply AG4. rewrite wa_unsigned by lia. apply ACsh. exact Hy. }
  assert (GA4 : rw_cells asegs m4 As (isA_cells haII L0 sa)).
  { apply (rw_cells_agree_nw asegs m m4 _ _ GA). eapply agree_sub; [exact AG4|]. intros y Hy. apply ACst.
    unfold isA_cells in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
  set (d := to_bytes (zc_input zc)) in *.
  assert (EAI : ain = Z.of_nat (length d)) by (unfold d, to_bytes; rewrite length_map; unfold zi_zcall; cbn [zc_input]; symmetry; exact LENW).
  assert (EBZ : bz8 d = zc_input zc) by (unfold d, to_bytes; apply bz8_to_bytes; exact RNGW).
  assert (BY4 : bytes_at asegs m4 (C + ti) d).
  { eapply bytes_at_agree; [exact BYW|]. intros y Hy. apply AG4. rewrite wa_unsigned by lia. apply ACq.
    change (to_bytes (zfirstn ain (zskipn ti comprc))) with d in Hy. rewrite <- EAI in Hy. lia. }
  assert (COND : (zlength (zc_input zc) =? 0) && (is_bits sa <? 8) = false).
  { destruct (zlength (zc_input zc) =? 0) eqn:E1; [|reflexivity]. destruct (is_bits sa <? 8) eqn:E2; [|reflexivity].
    exfalso. apply NB. apply Z.eqb_eq in E1. apply Z.ltb_lt in E2. rewrite ZLI in E1. split; assumption. }
  destruct (CD COND) as [CDE COK].
  (* G2: B -> the reset call or the exit.  Each arithmetic premise is its own assertion over a cleared context:
     as `ltac:(lia)` arguments against the whole context the call ran past the 300 s guard (build f49). *)
  assert (P_MR : HEAD <= is_mode sa <= SYNC) by (clear - MR; unfold HEAD, MEM, SYNC in *; lia).
  assert (P_FLR : - 2^31 <= is_flags sa < 2^31) by (rewrite Fa; clear; lia).
  assert (P_NI0 : 0 < C + ti) by (clear - C0 T0; lia).
  assert (P_NIH : C + ti + ain < 2^47) by (clear - NILO LOZ USPH; lia).
  assert (P_TIH : ti + ain < 2^63) by (clear - NILO LOZ USPH C0; lia).
  assert (P_LOB : lo <= spb) by (clear - HSPB LOZ; lia).
  assert (P_SPH : spb + 240 < 2^47) by (clear - HSPB USPH SPB32; lia).
  assert (P_F0 : 0x61a000 <= Fr) by (clear - FSEG; lia).
  assert (P_FLO : Fr + 64 <= lo) by (clear - FR1' LOW; lia).
  assert (P_FH : Fr + 64 < 2^47) by (clear - P_FLO LOZ USPH; lia).
  assert (P_APA : apart Fr 64 As 7176) by (unfold apart; clear - APA0; lia).
  assert (P_SHA : As + 7176 <= shad Fr \/ shad Fr + 8 <= As) by (clear - SHA0; lia).
  assert (P_APS : apart Fr 64 S 112) by (unfold apart; clear - DFf SF1 SF2 FSN; lia).
  assert (P_SHS : S + 112 <= shad Fr \/ shad Fr + 8 <= S) by (clear - SHf SF1 SF2 FSN; lia).
  assert (P_NIF : C + ti + ain <= Fr \/ Fr + 64 <= C + ti) by (clear - NIF0 Q1 Q2; lia).
  assert (P_INQ : exists q l, In (q, l) (rt_live RT Σ1) /\ q <= C + ti /\ C + ti + ain <= q + l) by (exists q, l; split; [exact INq1| split; assumption]).
  unfold isy_chk_regs in Hc1'. cbv zeta in Hc1'.
  eapply (cps_realizes asegs _ _ T cf1). 2: exact Hc1'.
  { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
    exact (isy_mid RT AF lo spb f Fr k L0 sa d hb (C + ti) ain ti no ao to (zs_msg z) (zs_adler z) p1 p2 p3 dt resv
             j24 j32 j40 j48 j56 j64 j72 j80 j88
             (wz ISY_RA1) (wz spb) gp (wz TP_A) w0 w1 w2 (wz usp) (wz Fr) y12 y13 (wz (Z.shiftr (S + 56) 3 + SHB)) (wz 31) e7 (wz (S + 72)) s4 s6 s7
             (wz (shad Fr)) (wz (Z.shiftr (S + 72) 3 + SHB)) w3 w4 w5 w6 Σ1 F2 fc2 m4
             LAY P_MR BR HR P_FLR NS EAI AH P_NI0 P_NIH T0 P_TIH
             LOS P_LOB P_SPH AsLO SLO P_F0 F64 FPL P_FLO P_FH
             P_APA P_SHA P_APS P_SHS P_NIF NIA
             MI4 ART4 LOW1 INAs1 INF INf1 SF1 SF2 P_INQ BY4 CELLS4 ZS4 GA4 HBUF4 SHF4 SL4). }
  cbv beta. intros cf2 Hc2.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & PRED & Hc2'). clear Hc2. cbv zeta in PRED.
  destruct PRED as (m5 & hb' & MU5 & WM5 & MI5 & CELLS5 & ZS5 & GA5 & HBUF5 & SHF5 & GR & LR & ALT2).
  rewrite EBZ in CELLS5, GA5, GR, LR, ALT2.
  set (sE := sync_enter sa) in *.
  set (got := fst (syncsearch_loop (zc_input zc) (is_have sE) 0)) in *.
  set (len := snd (syncsearch_loop (zc_input zc) (is_have sE) 0)) in *.
  unfold isy_midW in MU5.
  assert (ART5 : ART RT Σ1 m5).
  { apply (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 LOW1 MU5 WM5).
    apply wclient_cons; [intros y Hy; right; right; left; exists As, 7176; split; [exact INAs1| lia]|].
    apply wclient_cons; [intros y Hy; right; right; left; exists As, 7176; split; [exact INAs1| lia]|].
    apply wclient_cons; [intros y Hy; right; right; left; exists As, 7176; split; [exact INAs1| lia]|].
    apply wclient_cons; [intros y Hy; right; right; right; left; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [intros y Hy; right; right; right; left; exists f, k; split; [exact INf1| lia]|].
    apply wclient_cons; [intros y Hy; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  assert (AGP5 : agree_on PXp m m5).
  { eapply agree_trans; [exact AGP4|]. apply (agree_of_munch _ _ _ _ MU5). intros y [Hy HO]. cbn [outside] in HO |- *.
    destruct (isy_fresh_frame_apart RT AF Σ Σ1 m4 usp Fr y ART4 FRS1 LV1 SP1 USPH ltac:(unfold STACK_WIN; lia) Hy) as [N1 N2].
    (* lia over cleared contexts only: against the whole context this step ran past the 300 s guard (build f52) *)
    destruct HO as (O1 & O2 & _).
    destruct (ACL y Hy) as [K|K]; clear - N1 K O1 O2 HSPB P_LOB; repeat split; lia. }
  assert (SAV5 : rw_cells asegs m5 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport asegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from].
    clear - AsLO P_FLO SLO HSPB P_LOB LOZ. lia. }
  assert (HDR5 : rw_cells asegs m5 Fr [C8 (wz ISY_MAGIC); C8 (wz ISY_DESCR); C8 (wz ISY_ENTRY)]).
  { eapply (rw_cells_transport asegs _ m4 m5); [exact HDR4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from].
    clear - APA0 DFf SF1 SF2 FSN P_FLO P_LOB. lia. }
  assert (WM05 : wmono asegs m m5) by exact (wmono_trans asegs m m4 m5 WM4 WM5).
  destruct ALT2 as [(E4 & SLF & v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & ->)
                   |(N4 & v1 & v5 & v6 & v7 & v12 & v13 & v14 & v15 & v16 & v17 & v20 & v21 & v22 & v23 & v28 & v29 & v30 & v31 & ->)].
  2: { (* the exit with Z_DATA_ERROR *)
    assert (EZR : inflateSync_p sa zc = (iset_have sE got, mkZRet len [] (zs_set_total_in (wrap64 (ti + len)) z) Z_DATA_ERROR))
      by (rewrite EP; exact (CDE N4)).
    assert (EWR : wrap64 (ti + len) = ti + len) by (apply isy_wrap64; clear - LR T0 P_TIH; lia).
    eapply (isy_fin T Σ1 Fr (iset_have sE got) (mkZRet len [] (zs_set_total_in (wrap64 (ti + len)) z) Z_DATA_ERROR) m5 (wz (-3))
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 cf2
              Hk FRS1 LV1 SP1 CR1 EZR ART5 MI5 WM05 SHF5 HDR5 SAV5 AGP5).
    4: exact Hc2'.
    - cbn [zr_rc]. symmetry. exact isy_wint_m3.
    - cbn [zr_strm zr_consumed]. unfold zs_set_total_in. cbn [zs_total_in zs_total_out]. rewrite EWR.
      apply (proj1 (rw_cells_app m5 S (zs_pub (C + ti + len) (ain - len) (ti + len) no ao to p1 p2) _)) in CELLS5. destruct CELLS5 as [P5 _].
      replace (C + (ti + len)) with (C + ti + len) by lia. exact P5.
    - cbn [zr_rc]. intros E. unfold Z_DATA_ERROR, Z_OK in E. discriminate E. }
  (* the found path: the state at the call of inflateReset *)
  destruct (isy_enter_keep sa NS) as (EFL & ERWE & ESA & EBA & EWA & EMO). fold sE in EFL, ERWE, ESA, EBA, EWA, EMO.
  destruct (sync_enter_keep sa) as (_ & KW & KR & KB). fold sE in KW, KR, KB.
  pose proof LAY as (_ & _ & AP & _). unfold apart in AP.
  set (sG := iset_have sE got) in *.
  assert (LAYof : forall s', is_window_blk s' = is_window_blk sa -> ilay_okA haII L0 s').
  { intros s' E. unfold ilay_okA in *. rewrite E. exact LAY. }
  assert (LAYG : ilay_okA haII L0 sG) by (apply LAYof; exact KB).
  assert (GT4 : rw_cells asegs m4 (As + 7160) (isT_cells sa pad)).
  { apply (rw_cells_agree_nw asegs m m4 _ _ GT). eapply agree_sub; [exact AG4|]. intros y Hy. apply ACst.
    unfold isT_cells in Hy. cbn [cells_size csize Nat.add] in Hy. clear - Hy. lia. }
  assert (ET : isT_cells sG pad = isT_cells sa pad).
  { unfold isT_cells. change (is_sane sG) with (is_sane sE). change (is_back sG) with (is_back sE). change (is_was sG) with (is_was sE).
    rewrite ESA, EBA, EWA. reflexivity. }
  assert (GT5 : rw_cells asegs m5 (As + 7160) (isT_cells sG pad)).
  { rewrite ET. eapply (rw_cells_transport asegs _ m4 m5); [exact GT4| exact MU5| exact WM5|].
    unfold isT_cells. cbn [cells_size csize Nat.add disjoint_from]. clear - APA0 AP AsLO P_LOB. lia. }
  assert (STK5 : stk asegs m5 lo spb).
  { eapply stk_transport_disjoint; [exact STK4| exact MU5| exact WM5|]. cbn [disjoint_from]. clear - AsLO P_FLO SLO HSPB P_LOB. lia. }
  assert (MRG : HEAD <= is_mode sG <= SYNC) by (change (is_mode sG) with (is_mode sE); rewrite EMO; unfold HEAD, SYNC; clear; lia).
  assert (WBG : is_wbits sG = is_reqbits sG) by (change (is_wbits sE = is_reqbits sE); rewrite KW, KR, WB, RB; reflexivity).
  assert (RBG : 0 <= is_reqbits sG < 2^31) by (change (is_reqbits sG) with (is_reqbits sE); rewrite KR, RB; clear; lia).
  assert (RWG : 0 <= is_reqwrap sG < 2^31) by (change (is_reqwrap sG) with (is_reqwrap sE); rewrite ERWE, RW; clear; lia).
  assert (P_STKR : lo + RT_STACK + 144 <= spb) by (unfold RT_STACK; clear - HSPB LOZ; lia).
  assert (P_SPB16 : spb + 16 <= 2^47) by (clear - HSPB USPH; lia).
  assert (P_M16 : spb mod 16 = 0) by (clear - SPB32; Z.div_mod_to_equations; lia).
  (* G3: inflateReset *)
  eapply (cps_realizes asegs _ _ T cf2).
  { exact (isy_reset_cps RT AF MSET PMc FDO MST Σ1 lo spb f k L0 sG (C + ti + len) (ain - len) (ti + len) no ao to (zs_msg z) (zs_adler z) p1 p2 p3 pad dt resv
             gp (wz TP_A) v5 v6 v7 (wz usp) (wz spb) v11 v12 v13 v14 v15 v16 v17 (wz S) (wz (S + 72)) (wz (Z.shiftr (S + 16) 3 + SHB)) (wz (S + 16)) (wz (ti + len))
             (wz (Z.shiftr (S + 40) 3 + SHB)) (wz Fr) (wz (shad Fr)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) v28 v29 v30 v31 F2 fc2 m5
             LAYG MRG WBG RBG RWG STK5 P_STKR LOS P_SPB16 P_M16 MI5 SLO AsLO ART5 LOW1 INAs1 INf1 SF1 SF2 CELLS5 ZS5 GA5 GT5). }
  { exact Hc2'. }
  intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m6 & u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & F3 & fc3
                                                   & -> & ART6 & MI6 & WM6 & STK6 & CELLS6 & ZS6 & GA6 & GT6 & AG6) & Hc3'). clear Hc3.
  assert (SL6 : rw_cells asegs m6 (spb + 24) (isy_slotsR L0 Fr to (is_flags sE))).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ SLF). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
    apply AG6; [left; unfold USTACK_TOP; clear - Ha P_SPH; lia| unfold irg_W; cbn [outside]; clear - Ha AsLO SLO P_LOB; repeat split; lia]. }
  assert (SAV6 : rw_cells asegs m6 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ SAV5). intros a Ha. unfold isaved_regs in Ha. cbn [cells_size csize Nat.add] in Ha.
    apply AG6; [left; unfold USTACK_TOP; clear - Ha HSPB USPH; lia| unfold irg_W; cbn [outside]; clear - Ha AsLO SLO P_LOB HSPB; repeat split; lia]. }
  assert (HDR6 : rw_cells asegs m6 Fr [C8 (wz ISY_MAGIC); C8 (wz ISY_DESCR); C8 (wz ISY_ENTRY)]).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ HDR5). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
    apply AG6; [right; right; right; left; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; clear - Ha; lia]
               | unfold irg_W; cbn [outside]; clear - Ha APA0 DFf SF1 SF2 FSN P_FLO P_LOB; repeat split; lia]. }
  assert (SHF6 : rw_cells asegs m6 (shad Fr) ifake_sh).
  { apply (rw_cells_agree_nw asegs m5 m6 _ _ SHF5). intros a Ha. unfold ifake_sh in Ha. cbn [cells_size csize Nat.add] in Ha.
    apply AG6; [do 4 right; exists Fr, 0%nat; split; [exact INF|]; change (fs_size 0) with 64; rewrite (shad_add Fr 64) by lia; change (64 / 8) with 8; clear - Ha; lia
               | unfold irg_W; cbn [outside]; clear - Ha SHA0 SHf SF1 SF2 FSN SRF LOS P_LOB; repeat split; lia]. }
  (* W6: after the reset *)
  assert (EFLE : is_flags sE = 0) by (rewrite EFL; exact Fa).
  set (sR := irg_keep (irg_s1 sG)) in *.
  assert (LAYR : ilay_okA haII L0 sR) by (apply LAYof; exact KB).
  assert (WRR : 0 <= is_wrap sR < 2^31) by (change (is_wrap sR) with (is_reqwrap sE); rewrite ERWE, RW; clear; lia).
  assert (WBR : 0 < is_wbits sR < 2^31) by (change (is_wbits sR) with (is_wbits sE); rewrite KW, WB; clear; lia).
  eapply (cps_realizes asegs _ _ T cf3). 2: exact Hc3'.
  { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
    exact (isy_wR RT AF lo spb f Fr k L0 sR (C + ti + len) (ain - len) (ti + len) no ao to (is_flags sE)
             (if is_reqwrap sG =? 0 then zs_adler z else Z.land (is_reqwrap sG) 1) p1 p2 p3 resv
             (wz ISY_RST_RA) (wz spb) gp (wz TP_A) u5 u6 u7 (wz usp) (wz 0) u11 u12 u13 u14 u15 u16 u17 (wz (S + 72)) (wz Fr) (wz (shad Fr))
             (wz (Z.shiftr (S + 72) 3 + SHB)) u28 u29 u30 u31 Σ1 F3 fc3 m6
             LAYR ltac:(rewrite EFLE; clear; lia) WRR WBR LOS P_LOB P_SPH SLO AsLO MI6 ART6 LOW1 INAs1 INf1 SF1 SF2 CELLS6 ZS6 GA6 SL6). }
  cbv beta. intros cf4 Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m7 & MU7 & WM7 & MI7 & CELLS7 & ZS7 & GA7 & r5 & r6 & r7 & r12 & r13 & r14 & r15 & r16 & r17 & r20 & r21 & r22 & r23 & r28 & r29 & r30 & r31 & ->) & Hc4'). clear Hc4.
  (* the exit with Z_OK *)
  unfold isy_rstW in MU7.
  assert (ART7 : ART RT Σ1 m7).
  { apply (ART_of_munch RT AF Σ1 m6 m7 _ lo ART6 LOW1 MU7 WM7).
    apply wclient_cons; [intros y Hy; right; right; left; exists As, 7176; split; [exact INAs1| clear - Hy; lia]|].
    apply wclient_cons; [intros y Hy; right; right; right; left; exists f, k; split; [exact INf1| clear - Hy SF1 SF2; lia]| apply wclient_nil]. }
  assert (SAV7 : rw_cells asegs m7 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport asegs _ m6 m7); [exact SAV6| exact MU7| exact WM7|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from].
    clear - AsLO SLO HSPB P_LOB LOZ. lia. }
  assert (HDR7 : rw_cells asegs m7 Fr [C8 (wz ISY_MAGIC); C8 (wz ISY_DESCR); C8 (wz ISY_ENTRY)]).
  { eapply (rw_cells_transport asegs _ m6 m7); [exact HDR6| exact MU7| exact WM7|]. cbn [cells_size csize Nat.add disjoint_from].
    clear - APA0 DFf SF1 SF2 FSN. lia. }
  assert (SHF7 : rw_cells asegs m7 (shad Fr) ifake_sh).
  { eapply (rw_cells_transport asegs _ m6 m7); [exact SHF6| exact MU7| exact WM7|]. unfold ifake_sh. cbn [cells_size csize Nat.add disjoint_from].
    clear - SHA0 SHf SF1 SF2 FSN. lia. }
  assert (GT7 : rw_cells asegs m7 (As + 7160) (isT_cells sR pad)).
  { eapply (rw_cells_transport asegs _ m6 m7); [exact GT6| exact MU7| exact WM7|]. unfold isT_cells. cbn [cells_size csize Nat.add disjoint_from].
    clear - AP. lia. }
  assert (AGP7 : agree_on PXp m m7).
  { eapply agree_trans; [exact AGP5|]. eapply agree_trans.
    - intros a Ha. cbv beta in Ha. destruct Ha as [Hy HO]. cbn [outside] in HO. destruct HO as (O1 & O2 & O3 & _). apply AG6.
      + apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp (rt_live RT Σ1) (rt_frames RT Σ1) spb (bv_unsigned a) Hy);
          [intros e He; rewrite LV1; exact He| intros e He; rewrite FRS1; right; exact He| clear - HSPB; lia].
      + unfold irg_W. cbn [outside]. destruct (ACL _ Hy) as [K|K]; clear - K O1 O2 O3 HSPB P_LOB; repeat split; lia.
    - apply (agree_of_munch _ _ _ _ MU7). intros y Hy. cbv beta in Hy. destruct Hy as [_ HO]. cbn [outside] in HO |- *.
      destruct HO as (O1 & O2 & _). clear - O1 O2. repeat split; lia. }
  assert (WM07 : wmono asegs m m7) by exact (wmono_trans asegs m m5 m7 WM05 (wmono_trans asegs m5 m6 m7 WM6 WM7)).
  assert (EZR : inflateSync_p sa zc = (isy_rst_st sR 0, mkZRet len [] (mkZS (wrap64 (ti + len)) to
                                                         (if is_reqwrap sa =? 0 then zs_adler z else Z.land (is_reqwrap sa) 1) 0 MSG_NULL) Z_OK))
    by (rewrite EP; exact (COK E4)).
  assert (EWR : wrap64 (ti + len) = ti + len) by (apply isy_wrap64; clear - LR T0 P_TIH; lia).
  change (is_reqwrap sG) with (is_reqwrap sE) in CELLS7. rewrite ERWE in CELLS7.
  eapply (isy_fin T Σ1 Fr (isy_rst_st sR 0) (mkZRet len [] (mkZS (wrap64 (ti + len)) to
                                                (if is_reqwrap sa =? 0 then zs_adler z else Z.land (is_reqwrap sa) 1) 0 MSG_NULL) Z_OK) m7 (wz 0)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc3 cf4
            Hk FRS1 LV1 SP1 CR1 EZR ART7 MI7 WM07 SHF7 HDR7 SAV7 AGP7).
  4: exact Hc4'.
  - cbn [zr_rc]. symmetry. exact isy_wint_0.
  - cbn [zr_strm zr_consumed zs_total_in zs_total_out]. rewrite EWR.
    apply (proj1 (rw_cells_app m7 S (zs_pub (C + ti + len) (ain - len) (ti + len) no ao to p1 p2) _)) in CELLS7. destruct CELLS7 as [P7 _].
    replace (C + (ti + len)) with (C + ti + len) by (clear; lia). exact P7.
  - intros _ m3 AGX. cbn [zr_strm].
    split.
    + (* the private half of the stream *)
      unfold izq. exists (wz 0), p3, resv. cbn [zs_msg zs_adler].
      apply (proj1 (rw_cells_app m7 S (zs_pub (C + ti + len) (ain - len) (ti + len) no ao to p1 p2) _)) in CELLS7. destruct CELLS7 as [_ Q7].
      apply (rw_cells_agree_nw asegs m7 m3 _ _ Q7). eapply agree_sub; [exact AGX|]. intros y Hy. apply ACs.
      unfold zs_pub, irg_priv0 in Hy. cbn [cells_size csize Nat.add] in Hy. clear - Hy. lia.
    + (* the state *)
      assert (OK1 : zr_rc (snd (sync_pure sa zc)) = Z_OK) by (rewrite <- EP, EZR; reflexivity).
      pose proof (sync_pure_ok_post sa zc NS OK1) as POST. cbv zeta in POST. rewrite <- EP, EZR in POST. cbn [fst] in POST.
      destruct POST as (Am & Aw & Af & Al & Ahd & Ahe & Awb & Aws & Awh & Awn & Awi & Abk & Aho & Abi & Ack & Ale & Awo & Aco & _).
      destruct ST as [_ _ Gl Gw Gc Gwin ARRS _].
      assert (AGm3 : forall A B, (forall y, A <= y < B -> PXp y) -> 0 <= A -> B <= 2^64 -> agree_iv A B m m3).
      { intros A B H H0 H1 y Hy. specialize (H y Hy). cbv beta in H.
        assert (EU : bv_unsigned (wa y) = y) by (apply wa_unsigned; clear - Hy H0 H1; lia).
        transitivity (m7 (wa y)); [apply AGX; rewrite EU; exact (proj1 H)| apply AGP7; cbv beta; rewrite EU; exact H]. }
      constructor.
      * unfold isA. rewrite EFLE in GA7.
        apply (rw_cells_agree_nw asegs m7 m3 _ _ GA7). eapply agree_sub; [exact AGX|]. intros y Hy. apply ACst.
        unfold isA_cells in Hy. cbn [cells_size csize Nat.add] in Hy. clear - Hy. lia.
      * exists pad. rewrite (isy_rst_st_T sR 0 pad). apply (rw_cells_agree_nw asegs m7 m3 _ _ GT7). eapply agree_sub; [exact AGX|]. intros y Hy. apply ACst.
        unfold isT_cells in Hy. cbn [cells_size csize Nat.add] in Hy. clear - Hy. lia.
      * unfold ilens. rewrite Ale. apply (ilens_agree asegs m m3 L0 sa Gl). apply AGm3; [| clear - As0; lia| clear - AsH; lia].
        intros y Hy. split; [apply ACst; clear - Hy; lia| cbn [outside]; clear - Hy AP; repeat split; lia].
      * unfold iwork. rewrite Awo. apply (iwork_agree asegs m m3 L0 sa Gw). apply AGm3; [| clear - As0; lia| clear - AsH; lia].
        intros y Hy. split; [apply ACst; clear - Hy; lia| cbn [outside]; clear - Hy AP; repeat split; lia].
      * unfold icodes. rewrite Aco. apply (icodes_agree asegs m m3 L0 sa Gc). apply AGm3; [| clear - As0; lia| clear - AsH; lia].
        intros y Hy. split; [apply ACst; clear - Hy; lia| cbn [outside]; clear - Hy AP; repeat split; lia].
      * unfold iwin. rewrite Abk, Awi. apply (iwin_agree asegs m m3 L0 sa Gwin). intros NE.
        pose proof (ichunks_eq_inv L0 sa w As (eq_sym ECH)) as [_ HW].
        pose proof LAY as (_ & _ & _ & _ & _ & LW). destruct (LW NE) as ((W0 & _ & WH & _) & APW & APSW & _). unfold apart in APW, APSW.
        assert (INW : In (il_Aw L0, ZI_WIN) (rt_live RT Σ)).
        { rewrite LVE. clear - HW NE. destruct w as [Aw|]; [destruct HW as [_ ->]; left; reflexivity| exfalso; exact (NE HW)]. }
        apply AGm3; [| clear - W0; lia| clear - WH; lia].
        intros y Hy. split; [right; right; left; exists (il_Aw L0), ZI_WIN; split; [exact INW| exact Hy]|].
        cbn [outside]. clear - Hy APW APSW. repeat split; lia.
      * unfold iarrs in *. rewrite Ale, Awo, Aco, Abk, Awi. exact ARRS.
      * apply LAYof. exact Abk.
Qed.

End TOPF.

(** flush A's inflateSync walk on the frozen statement (A/Zg_isync_ifaceA.v, isya-z-r2) *)
Theorem inflateSync_proofF : forall RT, art_facts RT -> stack_malloc_contract RT 0 -> memset_icontract RT e_asan_memset -> inflateSync_cpsF RT.
Proof.
  intros RT AF SM0 MSET. unfold inflateSync_cpsF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S C cl As w base comprc x ain no ao p1 p2 lo
         FDO MST EA0 ETP PUB ZR LVE SOK ENV CBYT CRNG LCL C0 INC T0 A0 TA AH F0 ND NM B40 FRMAX CRED.
  destruct ZR as (L0 & sa & ECH & ES & [ZQ ST] & IR & TY & PT).
  destruct (ichunks_eq_inv L0 sa w As (eq_sym ECH)) as [EAs _].
  subst a0 tp S As.
  destruct SOK as (S8 & (f & k & INsf & SF1 & SF2) & ACCS).
  destruct ZQ as (dt & p3 & resv & ZQ).
  pose proof (ist_T _ _ _ _ _ ST) as (pad & GT).
  exact (isy_top RT AF SM0 MSET Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m C cl w base comprc x ain no ao p1 p2 lo L0 sa f k dt resv p3 pad
           FDO MST PUB ECH ZQ ST GT IR TY PT LVE S8 INsf SF1 SF2 ACCS ENV CBYT CRNG LCL C0 INC (conj T0 (conj A0 (conj TA AH))) F0 ND NM B40 FRMAX CRED
           t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).
Qed.
