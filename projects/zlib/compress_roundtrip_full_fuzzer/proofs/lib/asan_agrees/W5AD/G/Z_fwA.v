(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Z_fwA.v md5                                 ; global table               (14 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_fwA.v md5                                  *)
(* w5a-carry (            ): A/Z_fwA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_fw_model Z_fw_slide Z_fw_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_w0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_sloop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_slide.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_read.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_tail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_fwA_high.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma fwh_strm : forall s, ds_strm (fill_window_high s) = ds_strm s.
Proof. intros s. unfold fill_window_high. destruct (_ <? _); [| reflexivity]. destruct (_ <? _); [dsred; reflexivity|]. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma DST_set_strmA : forall {wsG hsG lbG : Z} (m : mem) L s c, DSTAGs haI asegs m L s wsG hsG lbG -> DSTAGs haI asegs m L (set_strm s c) wsG hsG lbG.
Proof.
  intros wsG hsG lbG m L s c ST. open_DSTAGs ST.
  constructor; [exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
Qed.

Lemma DST_rewindow : forall {wsG hsG lbG : Z} (m1 m2 : mem) L X w',
  DSTAGs haI asegs m1 L X wsG hsG lbG ->
  agree_iv (dl_As L) (dl_As L + 5968) m1 m2 -> agree_iv (dl_Ap L) (dl_Ap L + (2 * wsG)) m1 m2 -> agree_iv (dl_Ah L) (dl_Ah L + 2 * hsG) m1 m2 ->
  agree_iv (dl_Ab L) (dl_Ab L + 4 * lbG) m1 m2 ->
  u8arr asegs m2 (dl_Aw L) (av8 w' (2 * wsG)) -> arr_len w' = arr_len (ds_window X) ->
  DSTAGs haI asegs m2 L (set_window X w') wsG hsG lbG.
Proof.
  intros wsG hsG lbG m1 m2 L X w' ST AGs AGp AGh AGb WIN LW'. open_DSTAGs ST. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
  constructor; dsred.
  - destruct GA as (h1 & h2 & h3 & h4 & h5 & GA). exists h1, h2, h3, h4, h5. unfold dsA_cells in *. dsred.
    apply (rw_cells_agree asegs m1 m2 _ _ GA). eapply agree_iv_sub; [exact AGs| lia| cbn [cells_size csize Nat.add]; lia].
  - destruct GB as (h1 & h2 & h3 & GB). exists h1, h2, h3. unfold dsB_cells in *. dsred.
    apply (rw_cells_agree asegs m1 m2 _ _ GB). eapply agree_iv_sub; [exact AGs| lia| cbn [cells_size csize Nat.add]; lia].
  - unfold dsC, dsC_cells in *. dsred. apply (rw_cells_agree asegs m1 m2 _ _ GC). eapply agree_iv_sub; [exact AGs| lia| cbn [cells_size csize Nat.add]; lia].
  - destruct GD as (h0 & h1 & h2 & h3 & h4 & GD). exists h0, h1, h2, h3, h4. unfold dsD_cells in *. dsred.
    apply (rw_cells_agree asegs m1 m2 _ _ GD). eapply agree_iv_sub; [exact AGs| lia| cbn [cells_size csize Nat.add]; lia].
  - unfold dlt in *. dsred. apply (u16arr_agree asegs m1 m2 _ _ Glt). rewrite avct_length. eapply agree_iv_sub; [exact AGs| lia| lia].
  - unfold ddt in *. dsred. apply (u16arr_agree asegs m1 m2 _ _ Gdt). rewrite avct_length. eapply agree_iv_sub; [exact AGs| lia| lia].
  - unfold dbt in *. dsred. apply (u16arr_agree asegs m1 m2 _ _ Gbt). rewrite avct_length. eapply agree_iv_sub; [exact AGs| lia| lia].
  - unfold dblc, u16arr in *. dsred. apply (u8arr_agree asegs m1 m2 _ _ Gblc). rewrite u16s_length, av16_length. eapply agree_iv_sub; [exact AGs| lia| lia].
  - unfold dheap, u32arr in *. dsred. apply (u8arr_agree asegs m1 m2 _ _ Gheap). rewrite u32s_length, av32_length. eapply agree_iv_sub; [exact AGs| lia| lia].
  - unfold ddep in *. dsred. apply (u8arr_agree asegs m1 m2 _ _ Gdep). rewrite av8_length. eapply agree_iv_sub; [exact AGs| lia| lia].
  - unfold dwinGs. dsred. exact WIN.
  - unfold dprevGs, u16arr in *. dsred. apply (u8arr_agree asegs m1 m2 _ _ Gprev). rewrite u16s_length, av16_length. eapply agree_iv_sub; [exact AGp| lia| lia].
  - unfold dheadGs, u16arr in *. dsred. apply (u8arr_agree asegs m1 m2 _ _ Ghead). rewrite u16s_length, av16_length. eapply agree_iv_sub; [exact AGh| lia| lia].
  - unfold dpendGs in *. dsred. apply (u8arr_agree asegs m1 m2 _ _ Gpend). rewrite av8_length. eapply agree_iv_sub; [exact AGb| lia| lia].
  - constructor; dsred; first [rewrite LW' | idtac]; assumption.
  - exact LAY.
  - assumption.
  - assumption.
Qed.

Section FWG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma win_splice : forall {wsG : Z} Σ (m1 m2 : mem) L (W : list byte) sp' (ofs n : Z) (bs : list byte),
  u8arr asegs m1 (dl_Aw L) W -> Z.of_nat (length W) = (2 * wsG) -> 0 <= ofs -> 0 <= n -> ofs + n <= (2 * wsG) -> 0 < dl_Aw L -> dl_Aw L + (2 * wsG) <= 2^47 ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) sp' (dl_Aw L + ofs) n m1 m2 ->
  In (dl_Aw L, (2 * wsG)) (rt_live RT Σ) -> bytes_at asegs m2 (dl_Aw L + ofs) bs -> Z.of_nat (length bs) = n -> wmono asegs m1 m2 ->
  u8arr asegs m2 (dl_Aw L) (firstn (Z.to_nat ofs) W ++ bs ++ skipn (Z.to_nat ofs + Z.to_nat n) W).
Proof.
  intros wsG Σ m1 m2 L W sp' ofs n bs WIN LW O0 N0 LE A0 A47 PRES INw BS LBS WM.
  destruct (u8arr_split3 asegs m1 (dl_Aw L) W (Z.to_nat ofs) (Z.to_nat n) WIN ltac:(lia)) as (O1 & _ & O3). pose proof (proj2 WIN) as WR. rewrite LW in WR.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) sp' x /\ ~ (dl_Aw L + ofs <= x < dl_Aw L + ofs + n)) (bv_unsigned a) ->
                m2 a = m1 a) by (intros a [H1 H2]; exact (PRES a H1 H2)).
  apply u8arr_app. split.
  { apply (u8arr_agree asegs m1 m2 _ _ O1). rewrite length_firstn, Nat.min_l by lia.
    apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists (dl_Aw L), (2 * wsG); split; [exact INw| lia]| lia]. }
  rewrite length_firstn, Nat.min_l by lia. apply u8arr_app. split.
  { replace (dl_Aw L + Z.of_nat (Z.to_nat ofs)) with (dl_Aw L + ofs) by lia. split; [exact BS|]. rewrite LBS.
    apply (wr_at_transport asegs m1 m2); [| exact WM]. apply (wr_at_sub m1 (dl_Aw L) (2 * wsG)); [exact WR| lia| lia| lia]. }
  replace (dl_Aw L + Z.of_nat (Z.to_nat ofs) + Z.of_nat (length bs)) with (dl_Aw L + Z.of_nat (Z.to_nat ofs) + Z.of_nat (Z.to_nat n)) by lia.
  apply (u8arr_agree asegs m1 m2 _ _ O3). rewrite length_skipn.
  apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists (dl_Aw L), (2 * wsG); split; [exact INw| lia]| lia].
Qed.

Variables (Σ : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (inp : list Z) (nout lo sp_ : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 : list byte) (v8 v16 v24 : word) (me : mem) (T : TSet).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis ENV : denvAG RT Σ me L wsG hsG lbG sp_ lo.
Hypothesis LO : lo + 512 <= sp_.
Hypothesis DEPTH : lo + ZA_FW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) nout lo sp_.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ sp_ (dl_NI L) (zlength inp).

Hypothesis Hk : forall c', dpostA RT Σ PMc ra (wz sp_) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fw_W L wsG hsG lbG lo sp_) ZA_FW_COST me
                             (fun _ m' => DREPAGs haI asegs m' L (fill_window d) wsG hsG lbG) c' -> realizes asegs c' T.
Let S := dl_S L.
Let FRM := (fwA_slots L wsG hsG lbG v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition GINV (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  (forall m', munch (fw_W L wsG hsG lbG lo sp_) m m' -> wmono asegs m m' -> ART RT Σ m')
  /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp_ (fw_W L wsG hsG lbG lo sp_) me m /\ wmono asegs me m /\ mem_inv asegs m
  /\ stk asegs m lo (sp_ + -320) /\ rw_cells asegs m (sp_ + -320) FRM /\ zsh asegs m S 14
  /\ DSTAGs haI asegs m L X wsG hsG lbG /\ rw_cells asegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv).

Lemma G_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma G_INw : In (dl_Aw L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma G_INp : In (dl_Ap L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma G_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.
Lemma G_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Lemma G_WC : wclient (fw_W L wsG hsG lbG lo sp_) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. apply (fwA_wclient RT Σ L lo sp_ LV); [exact (deg_frame _ _ _ _ _ _ _ _ _ ENV)| pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV); lia]. Qed.

Lemma GINV_walk : forall X X' m m' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  GINV X m zp1 zp2 zp3 zresv -> munch (fw_W L wsG hsG lbG lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (sp_ + -320) ->
  rw_cells asegs m' (sp_ + -320) FRM -> zsh asegs m' S 14 -> DSTAGs haI asegs m' L X' wsG hsG lbG -> rw_cells asegs m' S (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) ->
  GINV X' m' zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zqv. intros (AM & PRES & WMe & _ & _ & _ & _ & _ & _) MU WM MI STK FR ZSH ST ZS.
  split; [intros m'' MU' WM'; apply AM; [exact (munch_trans _ _ _ _ MU MU')| exact (wmono_trans _ _ _ _ WM WM')]|].
  split; [intros a Ha Ho; rewrite (MU a Ho); exact (PRES a Ha Ho)|].
  split; [exact (wmono_trans _ _ _ _ WMe WM)|]. split; [exact MI|]. split; [exact STK|]. split; [exact FR|]. split; [exact ZSH|]. split; [exact ST| exact ZS].
Qed.

Lemma G_fin : forall X m zp1 zp2 zp3 zresv dF F (fc : fcsr0) c,
  GINV X m zp1 zp2 zp3 zresv -> dF = fill_window d -> ds_strm X = ds_strm (fill_window d) ->
  ASTA RT Σ PMc (finpost L wsG hsG lbG X lo sp_ gp (wz TP_A) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra F fc m dF zp1 zp2 zp3 zresv) c -> realizes asegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros (AM & PRES & WMe & _) EQF EQS Hc.
  destruct (ASTA_unpack RT Σ _ _ c Hc) as (ms & (v & m' & RS & MU & WM & MI & STK & ST & ZS & ZSH) & Hc'). clear Hc.
  apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; split; [unfold ZA_FW_COST; lia| exact (fun _ h => h)]]]]].
  assert (EU : bv_unsigned (wz sp_) = sp_) by (apply unsigned_lit; lia).
  eapply ASTA_conseq; [exact Hc'|]. intros ms0 <-. rewrite EU. exists v, m'. split; [exact RS|].
  split; [split; [exact (AM m' MU WM)| split; [exact MI| split; [exact (wmono_trans _ _ _ _ WMe WM)| exact STK]]]|].
  split; [intros a Ha Ho; rewrite (MU a Ho); exact (PRES a Ha Ho)|].
  subst dF. split; [exists zp1, zp2, zp3, zresv; rewrite <- EQS; exact ZS| exact ST].
Qed.

Lemma G_icpt : forall X (m m2 : mem) zp1 zp2 zp3 zresv dd n,
  GINV X m zp1 zp2 zp3 zresv -> rt_after RT Σ (sp_ + -320) lo m m2 -> rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -320) dd n m m2 ->
  dl_Aw L <= dd -> 0 <= n -> dd + n <= dl_Aw L + (2 * wsG) ->
  (forall m', munch (fw_W L wsG hsG lbG lo sp_) m2 m' -> wmono asegs m2 m' -> ART RT Σ m')
  /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) sp_ (fw_W L wsG hsG lbG lo sp_) me m2 /\ wmono asegs me m2 /\ mem_inv asegs m2
  /\ stk asegs m2 lo (sp_ + -320) /\ rw_cells asegs m2 (sp_ + -320) FRM /\ zsh asegs m2 S 14
  /\ rw_cells asegs m2 S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ agree_iv (dl_As L) (dl_As L + 5968) m m2 /\ agree_iv (dl_Ap L) (dl_Ap L + (2 * wsG)) m m2 /\ agree_iv (dl_Ah L) (dl_Ah L + 2 * hsG) m m2
  /\ agree_iv (dl_Ab L) (dl_Ab L + 4 * lbG) m m2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until n. intros (AM & PRES & WMe & MI & STK & FR & ZSH & ST & ZS) (ART2 & MI2 & WM2 & STK2) PRES2 D1 D2 D3.
  unfold S, FRM in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_sw _ _ _ _ _ LAY) as SEP8. pose proof (lag_wp _ _ _ _ _ LAY) as SEP10. pose proof (lag_wh _ _ _ _ _ LAY) as SEP9. pose proof (lag_wb _ _ _ _ _ LAY) as SEP11.
  pose proof (lag_Sw _ _ _ _ _ LAY) as SEP2. pose proof (lag_zw _ _ _ _ _ LAY) as SEP5. unfold apart, sh_apart in SEP8, SEP10, SEP9, SEP11, SEP2, SEP5.
  pose proof (deg_frame _ _ _ _ _ _ _ _ _ ENV) as HOME. pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -320) x /\ ~ (dd <= x < dd + n)) (bv_unsigned a) -> m2 a = m a)
    by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
  split.
  { intros m' MU WM. exact (ART_of_munch RT AF Σ m2 m' _ lo ART2 LOW MU WM G_WC). }
  split.
  { intros a Ha Ho. rewrite (PRES2 a); [exact (PRES a Ha Ho)| |].
    - apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia].
    - unfold fw_W in Ho. cbn [outside] in Ho. lia. }
  split; [exact (wmono_trans _ _ _ _ WMe WM2)|]. split; [exact MI2|]. split; [exact STK2|].
  split.
  { apply (rw_cells_agree asegs m m2 _ _ FR). apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| |].
    - unfold fwA_slots, fwA_saved. cbn [cells_size csize Nat.add app]. lia.
    - intros x Hx. unfold fwA_slots, fwA_saved in Hx. cbn [cells_size csize Nat.add app] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
  split.
  { eapply (shome_zsh_keep RT AF _ m m2 _ _ _ (dl_S L) HOME); [lia| exact ZSH| eassumption| home_incl|]. intros a Ha Hfs.
    apply PRES2; unfold wa; rewrite unsigned_lit by lia.
    - right; right; right; right. exact Hfs.
    - lia. }
  split.
  { apply (rw_cells_agree asegs m m2 _ _ ZS). apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| |].
    - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
    - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
      split; [home_ac| lia]. }
  split; [apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_As L), 5968; split; [exact G_INs| lia]| lia]]|].
  split; [apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_Ap L), (2 * wsG); split; [exact G_INp| lia]| lia]]|].
  split; [apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_Ah L), (2 * hsG); split; [exact G_INh| lia]| lia]]|].
  apply (agree_iv_of_pw _ m m2 _ _ PW); [lia| lia| intros x Hx; split; [right; right; left; exists (dl_Ab L), (4 * lbG); split; [exact G_INb| lia]| lia]].
Qed.

Lemma din_walk : forall (m m' : mem), din asegs m L inp -> munch (fw_W L wsG hsG lbG lo sp_) m m' -> din asegs m' L inp.
Proof using LO SPH IO GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m m' D MU. unfold din in *.
  apply (bytes_at_agree asegs m m' _ _ D). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ _ SEPis SEPiw SEPip SEPih _ SEPiS _ _ _ _ _ _ _ _].
  unfold apart in SEPis, SEPiw, SEPip, SEPih, SEPiS.
  eapply agree_iv_munch; [exact MU| lia| lia|]. unfold fw_W. cbn [disjoint_from]. unfold io_low in NI0. lia.
Qed.
Lemma din_icpt : forall (m m' : mem) dd n, din asegs m L inp -> rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -320) dd n m m' ->
  dl_Aw L <= dd -> dd + n <= dl_Aw L + (2 * wsG) -> din asegs m' L inp.
Proof using LO LOS SPH IO AL INO GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m m' dd n D PRES D1 D2. unfold din in *.
  apply (bytes_at_agree asegs m m' _ _ D). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ _ _ SEPiw _ _ _ _ _ _ _ _ _ _ _ _]. unfold apart in SEPiw.
  destruct INO as [E|[(p & pk & INp & P1 & P2)|(K1 & K2 & _)]].
  { rewrite E. intros a Ha. unfold zlength in Ha. cbn in Ha. lia. }
  - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -320) x /\ ~ (dd <= x < dd + n)) m m');
      [intros a [H1 H2]; exact (PRES a H1 H2)| lia| lia|].
    intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia].
  - apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -320) x /\ ~ (dd <= x < dd + n)) m m');
      [intros a [H1 H2]; exact (PRES a H1 H2)| lia| lia|].
    intros x Hx. split; [left; lia| lia].
Qed.

End FWG.
Arguments GINV : clear implicits.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

End THM.
