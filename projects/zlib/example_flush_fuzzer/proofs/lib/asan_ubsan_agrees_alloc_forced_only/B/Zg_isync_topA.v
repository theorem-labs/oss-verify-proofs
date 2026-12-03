(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync ZApiInst ZSyncInst ZSyncRel
  ZSyncStep ZSyncStep2 ZSyncStep3 RefInflateSafeD RefInflateSafeS2 RefInflateSafeTY RefInflateEqD RefInflateEqS RefInflateEqU.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_zriA Z_zriAF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_isync_ifaceA Zg_isync_defsA Zg_isync_chkA Zg_isync_cmtA Zg_iresetGA Zg_isync_rstA
  Zg_isync_epiA Zg_isync_fitA Zg_isync_midA Zg_isync_rstcA Zg_isync_epicA Zg_isync_headA Zg_isync_exitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section TOPB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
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

Hypothesis MST : mat_stable PMc.
Hypothesis PUB : rw_cells bsegs m S (zs_pub (C + ti) ain ti no ao to p1 p2).
Hypothesis ECH : i_chunks w As = ichunks L0 sa.
Hypothesis ZQ : rw_cells bsegs m (S + 48) (izs_priv_cells haII L0 (zs_msg z) (zs_adler z) dt p3 resv).
Hypothesis ST : IST haII bsegs m L0 sa.
Hypothesis GT : rw_cells bsegs m (As + 7160) (isT_cells sa pad).
Hypothesis HIREL : ICALLF sa sm.
Hypothesis HATY : ATY sa.
Hypothesis HPQ : PATIqF sa.
Hypothesis LVE : rt_live RT Σ = i_chunks w As ++ base.
Hypothesis S8 : S mod 8 = 0.
Hypothesis INsf : In (f, k) (rt_frames RT Σ).
Hypothesis SF1 : f <= S.
Hypothesis SF2 : S + 112 <= f + fs_size k - 8.
Hypothesis ACCS : acc bsegs m S 112.
Hypothesis ENV : za_env RT Σ m sp lo.
Hypothesis CBYT : bytes_at bsegs m C (to_bytes comprc).
Hypothesis CRNG : Forall (fun c => 0 <= c < 256) comprc.
Hypothesis LCL : zlength comprc = cl.
Hypothesis C0 : 0 < C.
Hypothesis INC : in_chunk base C cl.
Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti + ain <= cl /\ ain < 2^31.
Hypothesis F0 : is_flags sm = 0.
Hypothesis ND : is_mode sm <> DICT.
Hypothesis NM : is_mode sm <> MEM.
Hypothesis B40 : is_bits sm < 40.

(** the facts of the entry state, unpacked once (F's record and proof, on bsegs) *)
Record isy_entry : Prop := mkIE {
  ie_HA : ART RT Σ m; ie_MI : mem_inv bsegs m; ie_STK : stk bsegs m lo usp;
  ie_LOW : rt_sp0 RT Σ - STACK_WIN <= lo; ie_LOZ : lo + 0x20000 <= usp; ie_USPH : usp + 16 <= 2^47; ie_USP16 : usp mod 16 = 0;
  ie_LOS : 0x7fff7f800000 <= lo;
  ie_LAY : ilay_okA haII L0 sa; ie_GA : rw_cells bsegs m As (isA_cells haII L0 sa);
  ie_MR : HEAD <= is_mode sa <= MEM; ie_NS : is_mode sa <> SYNC; ie_Fa : is_flags sa = 0;
  ie_BR : 0 <= is_bits sa < 40; ie_HR : 0 <= is_hold sa < 2^64;
  ie_WB : is_wbits sa = 15; ie_RW : is_reqwrap sa = 5; ie_RB : is_reqbits sa = 15;
  ie_INAs : In (As, 7176) (rt_live RT Σ);
  ie_INC : exists q l, In (q, l) (rt_live RT Σ) /\ q <= C + ti /\ C + ti + ain <= q + l;
  ie_NIA : C + ti + ain <= As \/ As + 7176 <= C + ti;
  ie_AsLO : As + 7176 <= lo; ie_SLO : S + 112 <= lo; ie_NILO : C + ti + ain <= lo;
  ie_ZSH : zsh bsegs m S 14;
  ie_CELLS : rw_cells bsegs m S (zs_pub (C + ti) ain ti no ao to p1 p2 ++ izs_priv_cells haII L0 (zs_msg z) (zs_adler z) dt p3 resv)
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

(** what the raw lemma asks beyond A's entry facts: the state block's zero shadow, the input's shadow facts, the
    apartness of the stream and of the state block from the shadows of the state block and of the input, and the
    two shadow-base cells with their apartness *)
Lemma isy_entryB :
  zsh bsegs m As 897 /\ acc bsegs m (C + ti) ain
  /\ (As + 7176 <= shad As \/ shad As + 897 <= As) /\ (S + 112 <= shad As \/ shad As + 897 <= S)
  /\ (forall i, 0 <= i < ain -> shad (C + ti + i) < As \/ As + 7176 <= shad (C + ti + i))
  /\ (As + 7176 <= ISY_GOT_SHB \/ ISY_SHB_VAR + 8 <= As) /\ (S + 112 <= ISY_GOT_SHB \/ ISY_SHB_VAR + 8 <= S)
  /\ isy_shb_cells m.
Proof using All.
  destruct isy_entry_ok as [HA0 MI0 STK0 LOW LOZ USPH USP16 LOS LAY GA MR NS Fa BR HR WB RW RB INAs INCx NIA AsLO SLO NILO ZSH0 CELLS0].
  pose proof (ilayA_ranges haII L0 sa LAY) as ((As0 & As16 & AsH) & (S0 & S8' & SH & STOP) & _).
  pose proof (proj2 (af_acc_live RT AF Σ m As 7176 HA0 INAs)) as ACCA.
  pose proof (af_live_range RT AF Σ m As 7176 HA0 INAs) as (_ & _ & LRS).
  pose proof (af_frames_range RT AF Σ m f k HA0 INsf) as (_ & _ & FRS & _).
  destruct INCx as (q & l & INq & Q1 & Q2).
  pose proof (proj2 (af_acc_live RT AF Σ m q l HA0 INq)) as ACCq.
  assert (LOWu : rt_sp0 RT Σ - STACK_WIN <= usp) by (clear - LOW LOZ; lia).
  assert (ACst : forall y, As <= y < As + 7176 -> AC y).
  { intros y Hy. right; right; left. exists As, 7176. split; [exact INAs| exact Hy]. }
  assert (ACs : forall y, S <= y < S + 112 -> AC y).
  { intros y Hy. right; right; right; left. exists f, k. split; [exact INsf| clear - Hy SF1 SF2; lia]. }
  assert (A8 : As mod 8 = 0) by (clear - As16; Z.div_mod_to_equations; lia).
  split.
  { apply (zsh_of_acc m As 897 A8); [clear - As0; lia| change (8 * Z.of_nat 897) with 7176; clear - AsH; lia| exact ACCA]. }
  split; [exact (acc_sub bsegs m q l (C + ti) ain ACCq Q1 Q2)|].
  split.
  { pose proof (art_apart_shadow RT AF Σ m usp As 897 As (As + 7176) HA0 LOWu INAs A8 ltac:(clear - As0; lia) eq_refl ACst
                  ltac:(clear - As0; lia) ltac:(clear; lia) ltac:(clear - AsH; lia)) as H.
    change (Z.of_nat 897) with 897 in H. exact H. }
  split.
  { pose proof (art_apart_shadow RT AF Σ m usp As 897 S (S + 112) HA0 LOWu INAs A8 ltac:(clear - As0; lia) eq_refl ACs
                  ltac:(clear - S0; lia) ltac:(clear; lia) ltac:(clear - SH; lia)) as H.
    change (Z.of_nat 897) with 897 in H. exact H. }
  split.
  { intros i Hi.
    destruct (Z.lt_ge_cases (shad (C + ti + i)) As) as [H1|H1]; [left; exact H1|].
    destruct (Z.le_gt_cases (As + 7176) (shad (C + ti + i))) as [H2|H2]; [right; exact H2|].
    exfalso.
    apply (art_not_shadow RT AF Σ m usp q l (C + ti + i) (shad (C + ti + i)) HA0 LOWu INq ltac:(clear - Hi Q1 Q2; lia)
             (ACst _ (conj H1 H2)) ltac:(clear - H1 H2 As0 AsH; lia)).
    reflexivity. }
  split; [clear - LRS; unfold ISY_GOT_SHB, ISY_SHB_VAR, SEGTOP_A in *; lia|].
  split; [clear - FRS SF1 SF2; unfold ISY_GOT_SHB, ISY_SHB_VAR, SEGTOP_A in *; lia|].
  destruct (af_client_consts RT AF Σ m HA0) as (C1 & C2 & _). exact (conj C1 C2).
Qed.

(** the model side: the machine state's result and the statement's zi_sync (F's lemma) *)
Lemma isy_zi_sync :
  zi_sync comprc x ain = (mkIZ (fst (inflateSync_p sm zc)) (zr_strm (snd (inflateSync_p sa zc))),
                          zlength (zc_input zc) - zr_consumed (snd (inflateSync_p sa zc)), zr_rc (snd (inflateSync_p sa zc))).
Proof using All.
  destruct (sync_rel_step sa x comprc ain HIREL HPQ HATY F0 ND NM) as [RZ _]. cbv zeta in RZ.
  unfold zi_sync. cbv zeta. rewrite RZ. destruct (inflateSync_p sm zc) as [s' zr]. reflexivity.
Qed.

(** every return: from the returned machine state with the model's result (sA', zr) on sa, to the statement's post *)
Lemma isy_finB : forall (T : TSet) (sA' : inflate_state) (zr : ZRet) (m1 : word -> option byte) (rcw : word)
    (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) cf,
  (forall cf', (exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(is', ai', rc) := zi_sync comprc x ain in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ rw_cells bsegs m' S (zs_pub (C + zs_total_in (iz_z is')) ai' (zs_total_in (iz_z is')) no ao (zs_total_out (iz_z is')) p1' p2')
         /\ (rc = Z_OK -> zr_iAF m' S (i_chunks w As) is')) cf'
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - 1 <= rt_credit RT Σ') -> rz bsegs cf' T) ->
  inflateSync_p sa zc = (sA', zr) ->
  munch (isy_rstcWB L0 lo usp) m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo usp ->
  rcw = wint (zr_rc zr) ->
  rw_cells bsegs m1 S (zs_pub (C + zs_total_in (zr_strm zr)) (ain - zr_consumed zr) (zs_total_in (zr_strm zr)) no ao (zs_total_out (zr_strm zr)) p1 p2) ->
  (zr_rc zr = Z_OK -> IREPq haII bsegs m1 L0 sA' (zr_strm zr) /\ bk_ok sA') ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz usp) gp (wz TP_A) x5 x6 x7 s0 s1 rcw x11 x12 x13 x14 x15 x16 x17
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                         F (ret_pc ra) fc None m1 (seg_rom bsegs))) cf ->
  rz bsegs cf T.
Proof using All.
  intros T sA' zr m1 rcw x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 cf Hk EZR MU WM MI1 STK1 ERC PUBX HOK Hcf.
  destruct isy_entry_ok as [HA0 MI0 STK0 LOW LOZ USPH USP16 LOS LAY GA MR NS Fa BR HR WB RW RB INAs INCx NIA AsLO SLO NILO ZSH0 CELLS0].
  destruct RTI as (T0 & A0 & TA & AH).
  assert (ESP : wz usp = sp) by (rewrite Z_to_bv_bv_unsigned; reflexivity).
  assert (ZLI : zlength (zc_input zc) = ain).
  { unfold zi_zcall. cbn [zc_input]. unfold zlength.
    exact (proj1 (proj2 (isy_window m C comprc ti ain CBYT CRNG T0 A0 ltac:(rewrite LCL; exact TA)))). }
  apply Hk. exists Σ, p1, p2. rewrite isy_zi_sync. rewrite EZR. cbn [fst snd]. rewrite ZLI.
  split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]].
  apply (ASTA_conseq RT Σ _ _ _ cf Hcf). intros ms <-.
  exists m1.
  split; [rewrite ESP, ERC; unfold ret_st; do 16 eexists; reflexivity|].
  split.
  { unfold rt_after. split; [| split; [exact MI1| split; [exact WM| exact STK1]]].
    apply (ART_of_munch RT AF Σ m m1 _ lo HA0 LOW MU WM). unfold isy_rstcWB.
    apply wclient_cons; [intros y Hy; left; unfold USTACK_TOP; clear - Hy USPH; lia|].
    apply wclient_cons; [intros y Hy; right; right; right; left; exists f, k; split; [exact INsf| clear - Hy SF1 SF2; lia]|].
    apply wclient_cons; [intros y Hy; right; right; left; exists As, 7176; split; [exact INAs| clear - Hy; lia]|].
    apply wclient_cons; [intros y Hy; right; right; left; exists As, 7176; split; [exact INAs| clear - Hy; lia]| apply wclient_nil]. }
  split.
  { intros a HC HO. apply MU.
    pose proof (aclient_low' RT AF Σ m _ _ usp lo _ HA0 LOW (fun e H => H) (fun e H => H) HC) as ACL.
    unfold ZS_SIZEOF, i_chunks in HO. change (z_isize za) with 7176 in HO. unfold isy_rstcWB.
    destruct w; cbn [app map fst snd outside] in HO; cbn [outside]; clear - HO ACL; repeat split; lia. }
  split; [exact PUBX|].
  intros OK. unfold zr_iAF. exists L0, sA'.
  destruct (sync_rel_step sa x comprc ain HIREL HPQ HATY F0 ND NM) as [RZ ROK]. cbv zeta in RZ, ROK.
  rewrite EZR in RZ, ROK. cbn [fst snd] in RZ, ROK.
  destruct (ROK ltac:(rewrite <- RZ; exact OK)) as (IC' & PT' & TY').
  assert (EP : inflateSync_p sa zc = sync_pure sa zc).
  { apply inflateSync_p_pure; [apply INV_check; destruct HIREL as (_ & _ & I1 & _); exact I1| lia| lia]. }
  assert (OK1 : zr_rc (snd (sync_pure sa zc)) = Z_OK) by (rewrite <- EP, EZR; exact OK).
  pose proof (sync_pure_ok_post sa zc NS OK1) as POST. cbv zeta in POST. rewrite <- EP, EZR in POST. cbn [fst] in POST.
  destruct POST as (Am & Aw & Af & Al & Ahd & Ahe & Awb & Aws & Awh & Awn & Awi & Abk & _).
  destruct (HOK OK) as [IRQ BK].
  split; [unfold ichunks in *; rewrite Abk; exact ECH|].
  split; [reflexivity|].
  split; [exact IRQ|].
  split; [exact IC'|]. split; [exact TY'|]. split; [exact PT'| exact BK].
Qed.

(** the walk, for the unpacked entry facts *)
Lemma isy_top : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateSync m)))
    (fun cf => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(is', ai', rc) := zi_sync comprc x ain in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ rw_cells bsegs m' S (zs_pub (C + zs_total_in (iz_z is')) ai' (zs_total_in (iz_z is')) no ao (zs_total_out (iz_z is')) p1' p2')
         /\ (rc = Z_OK -> zr_iAF m' S (i_chunks w As) is')) cf
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - 1 <= rt_credit RT Σ').
Proof using All.
  intros. intros T c Hc Hk.
  destruct isy_entry_ok as [HA0 MI0 STK0 LOW LOZ USPH USP16 LOS LAY GA MR NS Fa BR HR WB RW RB INAs INCx NIA AsLO SLO NILO ZSH0 CELLS0].
  destruct isy_entryB as (ZA0 & ACCI & SAA & SAS & NSA & GAs & GS & CC).
  destruct RTI as (T0 & A0 & TA & AH).
  assert (ESP : wz usp = sp) by (rewrite Z_to_bv_bv_unsigned; reflexivity).
  rewrite <- ESP in Hc.
  assert (EP : inflateSync_p sa zc = sync_pure sa zc).
  { apply inflateSync_p_pure; [apply INV_check; destruct HIREL as (_ & _ & I1 & _); exact I1| lia| lia]. }
  pose proof (isy_pure_cases sa zc NS Fa) as CASES. cbv zeta in CASES. destruct CASES as [CB CD].
  destruct (isy_window m C comprc ti ain CBYT CRNG T0 A0 ltac:(rewrite LCL; exact TA)) as (BYW & LENW & RNGW).
  assert (ZLI : zlength (zc_input zc) = ain) by (unfold zi_zcall; cbn [zc_input]; unfold zlength; exact LENW).
  set (d := to_bytes (zc_input zc)) in *.
  assert (EAI : ain = Z.of_nat (length d)) by (unfold d, to_bytes; rewrite length_map; unfold zi_zcall; cbn [zc_input]; symmetry; exact LENW).
  assert (EBZ : bz8 d = zc_input zc) by (unfold d, to_bytes; apply bz8_to_bytes; exact RNGW).
  pose proof LAY as (_ & _ & AP & _). unfold apart in AP.
  assert (P_MR : HEAD <= is_mode sa <= SYNC) by (clear - MR; unfold HEAD, MEM, SYNC in *; lia).
  assert (P_FLR : 0 <= is_flags sa < 2^31) by (rewrite Fa; clear; lia).
  assert (P_WB : is_wbits sa = is_reqbits sa) by (rewrite WB, RB; reflexivity).
  assert (P_RBR : 0 < is_reqbits sa < 2^31) by (rewrite RB; clear; lia).
  assert (P_RWR : 0 <= is_reqwrap sa < 2^31) by (rewrite RW; clear; lia).
  assert (P_NI0 : 0 < C + ti) by (clear - C0 T0; lia).
  assert (P_NIH : C + ti + ain < 2^47) by (clear - NILO LOZ USPH; lia).
  assert (P_TIH : ti + ain < 2^63) by (clear - NILO LOZ USPH C0; lia).
  assert (P_TOR : 0 <= to mod 2^64 < 2^64) by (apply Z.mod_pos_bound; clear; lia).
  assert (P_LO : lo + 288 <= usp) by (clear - LOZ; lia).
  assert (CELLSm : rw_cells bsegs m S (zs_pub (C + ti) ain ti no ao (to mod 2^64) p1 p2
                                         ++ izs_priv_cells haII L0 (zs_msg z) (zs_adler z) dt p3 resv))
    by (rewrite isy_zs_pub_to; exact CELLS0).
  (* the one machine step: the raw end-to-end lemma *)
  eapply (cps_realizes bsegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ PMc _ _ MST). intros ms0 <-.
    exact (isy_rawB usp lo L0 sa d (C + ti) ain ti no ao (to mod 2^64) (zs_msg z) (zs_adler z) p1 p2 p3 pad dt resv
             ra gp (wz TP_A) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             LAY P_MR NS BR HR P_FLR P_WB P_RBR P_RWR EAI AH P_NI0 P_NIH T0 P_TIH P_TOR STK0 P_LO LOS USPH
             AsLO (or_intror SLO) SAA SAS (or_introl NILO) NIA NSA GAs GS MI0 CC BYW ACCI CELLSm ZSH0 GA GT ZA0). }
  cbv beta. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & PRED & Hc1'). clear Hc1. cbv beta zeta in PRED.
  rewrite !isy_zs_pub_to in PRED. rewrite EBZ in PRED.
  set (sE := sync_enter sa) in *.
  set (got := fst (syncsearch_loop (zc_input zc) (is_have sE) 0)) in *.
  set (len := snd (syncsearch_loop (zc_input zc) (is_have sE) 0)) in *.
  destruct PRED as (m1 & MU & WM & MI1 & STK1 & ZS1 & ZA1 & ALT).
  destruct ALT as [(E0 & B8 & CELLSx & GAx & GTx & y12 & y13 & y14 & y15 & ->)
                  |(NB & LR & [(N4 & CELLSx & GAx & GTx & z5 & z6 & z7 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & ->)
                              |(E4 & CELLSx & GAx & GTx & z5 & z6 & z7 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & ->)])].
  { (* the return with Z_BUF_ERROR *)
    assert (EZR : inflateSync_p sa zc = (sa, mkZRet 0 [] z Z_BUF_ERROR)).
    { rewrite EP. apply CB. rewrite ZLI. apply andb_true_intro. split; [apply Z.eqb_eq; exact E0| apply Z.ltb_lt; exact B8]. }
    eapply (isy_finB T sa (mkZRet 0 [] z Z_BUF_ERROR) m1 (wz (-5)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ cf1 Hk EZR MU WM MI1 STK1).
    4: exact Hc1'.
    - cbn [zr_rc]. symmetry. exact isy_wint_m5.
    - cbn [zr_strm zr_consumed]. replace (ain - 0) with ain by (clear; lia).
      exact (proj1 (proj1 (rw_cells_app m1 S _ _) CELLSx)).
    - cbn [zr_rc]. intros E. unfold Z_BUF_ERROR, Z_OK in E. discriminate E. }
  { (* the return with Z_DATA_ERROR *)
    assert (COND : (zlength (zc_input zc) =? 0) && (is_bits sa <? 8) = false).
    { destruct (zlength (zc_input zc) =? 0) eqn:E1; [|reflexivity]. destruct (is_bits sa <? 8) eqn:E2; [|reflexivity].
      exfalso. apply NB. apply Z.eqb_eq in E1. apply Z.ltb_lt in E2. rewrite ZLI in E1. split; assumption. }
    destruct (CD COND) as [CDE COK].
    assert (EZR : inflateSync_p sa zc = (iset_have sE got, mkZRet len [] (zs_set_total_in (wrap64 (ti + len)) z) Z_DATA_ERROR))
      by (rewrite EP; exact (CDE N4)).
    assert (EWR : wrap64 (ti + len) = ti + len) by (apply isy_wrap64; clear - LR T0 P_TIH; lia).
    eapply (isy_finB T (iset_have sE got) (mkZRet len [] (zs_set_total_in (wrap64 (ti + len)) z) Z_DATA_ERROR) m1 (wz (-3))
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ cf1 Hk EZR MU WM MI1 STK1).
    4: exact Hc1'.
    - cbn [zr_rc]. symmetry. exact isy_wint_m3.
    - cbn [zr_strm zr_consumed]. unfold zs_set_total_in. cbn [zs_total_in zs_total_out]. rewrite EWR.
      replace (C + (ti + len)) with (C + ti + len) by (clear; lia).
      exact (proj1 (proj1 (rw_cells_app m1 S _ _) CELLSx)).
    - cbn [zr_rc]. intros E. unfold Z_DATA_ERROR, Z_OK in E. discriminate E. }
  (* the return with Z_OK *)
  assert (COND : (zlength (zc_input zc) =? 0) && (is_bits sa <? 8) = false).
  { destruct (zlength (zc_input zc) =? 0) eqn:E1; [|reflexivity]. destruct (is_bits sa <? 8) eqn:E2; [|reflexivity].
    exfalso. apply NB. apply Z.eqb_eq in E1. apply Z.ltb_lt in E2. rewrite ZLI in E1. split; assumption. }
  destruct (CD COND) as [CDE COK].
  set (sG := iset_have sE got) in *.
  set (sR := irg_keep (irg_s1 sG)) in *.
  rewrite Fa in GAx.
  assert (EZR : inflateSync_p sa zc = (isy_rst_st sR 0, mkZRet len [] (mkZS (wrap64 (ti + len)) to
                                                         (if is_reqwrap sa =? 0 then zs_adler z else Z.land (is_reqwrap sa) 1) 0 MSG_NULL) Z_OK))
    by (rewrite EP; exact (COK E4)).
  assert (EWR : wrap64 (ti + len) = ti + len) by (apply isy_wrap64; clear - LR T0 P_TIH; lia).
  destruct (sync_enter_keep sa) as (_ & _ & _ & KB). fold sE in KB.
  assert (LAYof : forall s', is_window_blk s' = is_window_blk sa -> ilay_okA haII L0 s').
  { intros s' E. unfold ilay_okA in *. rewrite E. exact LAY. }
  pose proof (ilayA_ranges haII L0 sa LAY) as ((As0 & As16 & AsH) & (S0 & S8' & SH & STOP) & _).
  eapply (isy_finB T (isy_rst_st sR 0) (mkZRet len [] (mkZS (wrap64 (ti + len)) to
                                           (if is_reqwrap sa =? 0 then zs_adler z else Z.land (is_reqwrap sa) 1) 0 MSG_NULL) Z_OK) m1 (wz 0)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ cf1 Hk EZR MU WM MI1 STK1).
  4: exact Hc1'.
  - cbn [zr_rc]. symmetry. exact isy_wint_0.
  - cbn [zr_strm zr_consumed zs_total_in zs_total_out]. rewrite EWR.
    replace (C + (ti + len)) with (C + ti + len) by (clear; lia).
    exact (proj1 (proj1 (rw_cells_app m1 S _ _) CELLSx)).
  - intros _. cbn [zr_strm]. split; [| exact (isy_bk_ok (irg_s1 sG) 0)].
    split.
    + (* the private half of the stream *)
      unfold izq. exists (wz 0), p3, resv. cbn [zs_msg zs_adler].
      exact (proj2 (proj1 (rw_cells_app m1 S _ _) CELLSx)).
    + (* the state *)
      assert (OK1 : zr_rc (snd (sync_pure sa zc)) = Z_OK) by (rewrite <- EP, EZR; reflexivity).
      pose proof (sync_pure_ok_post sa zc NS OK1) as POST. cbv zeta in POST. rewrite <- EP, EZR in POST. cbn [fst] in POST.
      destruct POST as (Am & Aw & Af & Al & Ahd & Ahe & Awb & Aws & Awh & Awn & Awi & Abk & Aho & Abi & Ack & Ale & Awo & Aco & _).
      destruct ST as [_ _ Gl Gw Gc Gwin ARRS _].
      assert (AGm : forall A B, (forall y, A <= y < B -> outside (isy_rstcWB L0 lo usp) y) -> 0 <= A -> B <= 2^64 -> agree_iv A B m m1).
      { intros A B H H0 H1 y Hy. apply MU. rewrite wa_unsigned by (clear - Hy H0 H1; lia). exact (H y Hy). }
      constructor.
      * unfold isA. exact GAx.
      * exists pad. rewrite (isy_rst_st_T sR 0 pad). exact GTx.
      * unfold ilens. rewrite Ale. apply (ilens_agree bsegs m m1 L0 sa Gl). apply AGm; [| clear - As0; lia| clear - AsH; lia].
        intros y Hy. unfold isy_rstcWB. cbn [outside]. clear - Hy AP AsLO. repeat split; lia.
      * unfold iwork. rewrite Awo. apply (iwork_agree bsegs m m1 L0 sa Gw). apply AGm; [| clear - As0; lia| clear - AsH; lia].
        intros y Hy. unfold isy_rstcWB. cbn [outside]. clear - Hy AP AsLO. repeat split; lia.
      * unfold icodes. rewrite Aco. apply (icodes_agree bsegs m m1 L0 sa Gc). apply AGm; [| clear - As0; lia| clear - AsH; lia].
        intros y Hy. unfold isy_rstcWB. cbn [outside]. clear - Hy AP AsLO. repeat split; lia.
      * unfold iwin. rewrite Abk, Awi. apply (iwin_agree bsegs m m1 L0 sa Gwin). intros NE.
        pose proof (ichunks_eq_inv L0 sa w As (eq_sym ECH)) as [_ HW].
        pose proof LAY as (_ & _ & _ & _ & _ & LW). destruct (LW NE) as ((W0 & _ & WH & _) & APW & APSW & _). unfold apart in APW, APSW.
        assert (INW : In (il_Aw L0, ZI_WIN) (rt_live RT Σ)).
        { rewrite LVE. clear - HW NE. destruct w as [Aw|]; [destruct HW as [_ ->]; left; reflexivity| exfalso; exact (NE HW)]. }
        pose proof (af_live_range RT AF Σ m _ _ HA0 INW) as (_ & LRW & _).
        apply AGm; [| clear - W0; lia| clear - WH; lia].
        intros y Hy. unfold isy_rstcWB. cbn [outside]. clear - Hy APW APSW LRW LOW. repeat split; lia.
      * unfold iarrs in *. rewrite Ale, Awo, Aco, Abk, Awi. exact ARRS.
      * apply LAYof. exact Abk.
Qed.

End TOPB.

Theorem inflateSync_proofF : forall RT, art_facts RT -> inflateSync_cpsF RT.
Proof.
  intros RT AF. unfold inflateSync_cpsF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S C cl As w base comprc x ain no ao p1 p2 lo
         FDO MST EA0 ETP PUB ZR LVE SOK ENV CBYT CRNG LCL C0 INC T0 A0 TA AH F0 ND NM B40 FRMAX CRED.
  destruct ZR as (L0 & sa & ECH & ES & [ZQ ST] & IR & TY & PT & BK).
  destruct (ichunks_eq_inv L0 sa w As (eq_sym ECH)) as [EAs _].
  subst a0 tp S As.
  destruct SOK as (S8 & (f & k & INsf & SF1 & SF2) & ACCS).
  destruct ZQ as (dt & p3 & resv & ZQ).
  pose proof (ist_T _ _ _ _ _ ST) as (pad & GT).
  exact (isy_top RT AF Σ PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m C cl w base comprc x ain no ao p1 p2 lo L0 sa f k dt resv p3 pad
           MST PUB ECH ZQ ST GT IR TY PT LVE S8 INsf SF1 SF2 ACCS ENV CBYT CRNG LCL C0 INC (conj T0 (conj A0 (conj TA AH))) F0 ND NM B40
           t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).
Qed.
