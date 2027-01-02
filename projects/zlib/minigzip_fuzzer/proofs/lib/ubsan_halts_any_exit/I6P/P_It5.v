(*         2026-10-30 (P callee kits, TL 18:17Z): I6SF/S_It5 carried to the dsl plain image (SrcO_zlib_minigzip_fuzzer_repro, AddrP)
(* symoff: moved to the 1.4 link (zl14-85kb) *)
   by                  (inflate_table is efl <-> P relocation-only). *)
(* I6SF (       , 2026-10-30): the FLUSH side's copy of I6S/S_It5, on IK6P (the flush image's table addresses).
   I6S/S_It0 / 3 / 4 / 5 / 6 are shared with the dsl side (I6U/T_It1 .. T_It7), which needs IK6, so they stay on IK6 and
   the flush cone (I6S/S_It7, J6S/Itab6) uses these copies. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import Base.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import ZTac ZMem ZCall ZCallL ZArr ZArr4. From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK6P Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import P_It0 P_It1 P_It3 P_It4.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import ItCwDef.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Section S7IT5.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation cntAr := (cntA lf lens_ofs codes).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation work1Ar := (work1A lf lens_ofs codes wf).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).
#[local] Abbreviation CR := (cregs ty lf lens_ofs codes bits p pb sp vgp vtp).
#[local] Abbreviation SR := (sregs p).
#[local] Abbreviation CM := (cmem ty lf lens_ofs codes nx wf p sp).
#[local] Abbreviation SM := (smem p sp).
#[local] Abbreviation SP := (spure lf lens_ofs codes nx bits wf).

(* [comment removed for export] *)
Definition rsL : list (Z * Z) := [(sp + -136, 32); (p + 1368, 5776)].

Ltac xaddr := pose proof (xaddr_facts _ _ _ _ _ _ _ _ _ _ _ _ _ C) as (XS1 & XS2 & XA1 & XA2 & XB1 & XB2 & XN).

(* [comment removed for export] *)
Lemma cmem_mpost : forall M M' lo hi,
  CM M -> mpost R_segs M M' lo hi 0 0 ->
  ((lo = p + 1368 /\ hi = p + 7144) \/ (lo = sp + -136 /\ hi = sp + -104)) -> CM M'.
Proof.
  intros M M' lo hi HM [HA HW] Hr. pose proof C as C'. open_itc C'. xaddr. unfold ZSEP in *. open_cmem HM.
  unfold cmem. split_conj.
  - apply HW. exact Wf.
  - apply HW. exact Wp.
  - eapply mem_arr_magree; [exact HA | exact Hlens | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hwork | lia_std | lia_std].
  - eapply mem_u64_magree; [exact HA | exact Hnext | lia_std | rewrite two64_eq; lia_std | lia_std | lia_std].
  - eapply mem_u64_magree; [exact HA | exact HslD | lia_std | rewrite two64_eq; lia_std | lia_std | lia_std].
  - eapply mem_u64_magree; [exact HA | exact HslL | lia_std | rewrite two64_eq; lia_std | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hext | lia_std | lia_std].
  - eapply mem_arr_magree; [exact HA | exact Hbase | lia_std | lia_std].
Qed.

Lemma cnt_mpost : forall M M' f, mem_arr 2 R_segs M (sp + -136) 16 f -> mpost R_segs M M' (p + 1368) (p + 7144) 0 0 ->
  mem_arr 2 R_segs M' (sp + -136) 16 f.
Proof.
  intros M M' f H [HA HW]. pose proof C as C'. open_itc C'.
  eapply mem_arr_magree; [exact HA | exact H | lia_std | lia_std].
Qed.
(* [comment removed for export] *)

Lemma mpostL_of_tbl : forall M M', mpost R_segs M M' (p + 1368) (p + 7144) 0 0 -> mpostL R_segs M M' rsL.
Proof.
  intros M M' HP. pose proof (framed_mpostL_trans2 R_segs M M M' rsL _ _ _ _ (mpostL_refl R_segs M rsL) HP) as H.
  apply H; [left | right; lia]. cbn. right. left. lia.
Qed.
Lemma mpostL_of_cnt : forall M M', mpost R_segs M M' (sp + -136) (sp + -104) 0 0 -> mpostL R_segs M M' rsL.
Proof.
  intros M M' HP. pose proof (framed_mpostL_trans2 R_segs M M M' rsL _ _ _ _ (mpostL_refl R_segs M rsL) HP) as H.
  apply H; [left | right; lia]. cbn. left. lia.
Qed.

Lemma spure_st1 : forall st, SP st -> SP (tr_st1 X st).
Proof.
  intros st HP. open_spure HP. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl tr_st1]. split_conj; try assumption.
  - apply tr_count_range0. exact HCr.
  - apply tr_tbl1_range. exact HTr.
  - unfold tr_count. rewrite arr_len_set. exact CL.
  - rewrite it_fill_len_tr. exact TL.
Qed.
Lemma spure_st3 : forall st, SP st -> 0 <= tr_low X st < 32768 -> tr_drop X st = rt -> t_next st <= tr_next st -> SP (tr_st3 X st).
Proof.
  intros st HP HL HD HN. open_spure HP. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl tr_st3]. split_conj; try assumption.
  - unfold ZSEP. right. exact HL.
  - unfold ZSEP. right. exact HD.
  - lia_std.
  - lia_std.
  - apply tr_count_range0. exact HCr.
  - apply tr_tbl2_range. exact HTr.
  - unfold tr_count. rewrite arr_len_set. exact CL.
  - unfold tr_tbl2. rewrite arr_len_set. rewrite it_fill_len_tr. exact TL.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma trip_s : forall st Rb l M MD T,
  m_halted MD = None -> CR Rb l -> SR st Rb l -> CM M -> SM st M -> SP st ->
  it_trip_ok X 288 320 1444 st = true -> 1 <= mx ->
  (* s1 (zlib 1.4): a CODES step reads a symbol below 19, so NULL base / extra are not read (P_It3.wm_NE) *)
  (ty = CODES -> tr_w st + 1 < 20) ->
  (* s1 (p12, lext 203): a LENS step reads a symbol below 286, so lbase / lext are read below entry 29 *)
  (ty = LENS -> tr_w st < 286) ->
  (forall st' R' M', it_step X st = ItCont st' -> CR R' [] -> SR st' R' [] ->
      mpostL R_segs M M' rsL -> CM M' -> SM st' M' -> SP st' ->
      realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd R' []) M' MD) T) ->
  (forall st' R' M', it_step X st = ItBreak st' -> CR R' [] -> SR st' R' [] -> zget_l R' [] kS8 = t_len st' - t_drop st' ->
      mpostL R_segs M M' rsL -> CM M' -> SM st' M' -> SP st' ->
      0 <= t_len st' - t_drop st' <= 15 -> 0 <= t_used st' < 65536 -> 0 <= t_huff st' ->
      realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x638)) (zupd R' []) M' MD) T) ->
  (forall st' R' M', it_step X st = ItFail st' -> CR R' [] -> zget_l R' [] kA6 = 1 ->
      mpostL R_segs M M' rsL -> CM M' -> SM st' M' -> t_work st' = work1Ar ->
      (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st') j < 4294967296) ->
      realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd Rb l) M MD) T.
Proof.
  intros st Rb l M MD T Hh HC HS HM HSM HP TOK Hmx HCW HLW KC KB KF.
  pose proof HP as HP'. open_spure HP'. open_smem HSM.
  pose proof TOK as TOK'. trip_facts TOK'. unbox Fwm.
  assert (FwmN : it_match ty <= tr_w st -> tr_w st - it_match ty < NE ty)
    by (intros Hm0; eapply wm_NE; eassumption).
  eapply here_s; try eassumption; try lia.
  intros R1 HC1 HS1 L10 L9.
  eapply fill_s; try eassumption.
  { open_cmem HM. assumption. }
  intros R2 M2 HC2 HS2 L8 HPO1 Wp2 Htbl2.
  pose proof (cmem_mpost M M2 _ _ HM HPO1 ltac:(left; split; reflexivity)) as HM2.
  pose proof (cnt_mpost M M2 _ Hcnt HPO1) as Hcnt2.
  eapply count_s; try eassumption.
  - (* [comment removed for export] *)
    intros R3 M3 HC3 HS3 L8' HPO2 HM3 HSM3 Hbrk.
    eapply sub_s; try eassumption.
    + (* [comment removed for export] *)
      intros R4 HC4 HS4 Hsub. eapply (KC (tr_st1 X st) R4 M3); try assumption.
      * rewrite it_step_eq, Hbrk, Hsub. reflexivity.
      * eapply mpostL_trans; [apply mpostL_of_tbl; exact HPO1 | apply mpostL_of_cnt; exact HPO2].
      * apply spure_st1. exact HP.
    + (* [comment removed for export] *)
      intros R4 M4 HC4 HS4 HPO3 HM4 HSM4 Hsub Hne HCU HLOW HDR HNX. eapply (KC (tr_st3 X st) R4 M4); try assumption.
      * rewrite it_step_eq, Hbrk, Hsub. cbn [x_ty itm_ctx]. rewrite Hne. reflexivity.
      * eapply mpostL_trans; [apply mpostL_of_tbl; exact HPO1 |].
        eapply mpostL_trans; [apply mpostL_of_cnt; exact HPO2 | apply mpostL_of_tbl; exact HPO3].
      * apply spure_st3; assumption.
    + (* [comment removed for export] *)
      intros R4 HC4 LA6 Hsub Hne. eapply (KF (tr_st2 X st) R4 M3); try assumption.
      * rewrite it_step_eq, Hbrk, Hsub. cbn [x_ty itm_ctx]. rewrite Hne. reflexivity.
      * eapply mpostL_trans; [apply mpostL_of_tbl; exact HPO1 | apply mpostL_of_cnt; exact HPO2].
      * cbn [t_tbl tr_st2]. apply tr_tbl1_range. exact HTr.
  - (* [comment removed for export] *)
    intros R3 M3 HC3 HS3 L8' HPO2 HM3 HSM3 Hbrk.
    assert (EL : tr_len X st = t_len st).
    { unfold tr_brk in Hbrk. apply andb_prop in Hbrk as [B1 B2]. unfold tr_len. rewrite B1.
      cbn [x_max itm_ctx] in *. rewrite B2. reflexivity. }
    assert (HHF : 0 <= tr_huff st).
    { unfold tr_huff. pose proof (pow2_le15 (t_len st - 1) ltac:(lia)) as PL1.
      pose proof (incr_range (t_huff st) 32 (shl32 1 (t_len st - 1)) ltac:(rewrite shl32_1 by lia; lia)) as IR.
      rewrite <- it_incr_back_eq in IR. fold (tr_incr2 st) in IR. rewrite shl32_1 in IR by lia.
      destruct (Z.eqb_spec (tr_incr2 st) 0); cbn [negb]; [lia|].
      assert (0 <= Z.land (t_huff st) (tr_incr2 st - 1)) by (apply Z.land_nonneg; lia). lia. }
    eapply (KB (tr_st1 X st) R3 M3); try assumption.
    all: try (rewrite it_step_eq, Hbrk; reflexivity).
    all: try (cbn [t_len t_drop tr_st1]; rewrite EL; first [exact L8' | lia]).
    all: try (eapply mpostL_trans; [apply mpostL_of_tbl; exact HPO1 | apply mpostL_of_cnt; exact HPO2]).
    all: try (apply spure_st1; exact HP).
    all: cbn [t_used t_huff tr_st1]; first [exact HHF | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma main_loop_s : forall k st Rb l M0 M MD T,
  it_loop_ok k X 288 320 1444 st = true -> (ty = CODES -> it_loop_cw k X st) ->
  (ty = LENS -> it_loop_lw k X st) ->   (* s1 (p12, lext 203): the LENS read range *)
  1 <= mx ->
  m_halted MD = None -> CR Rb l -> SR st Rb l -> CM M -> SM st M -> SP st ->
  mpostL R_segs M0 M rsL ->
  (forall st' R' M', it_loop_n X (Z.of_nat k) st = inl st' ->
      CR R' [] -> SR st' R' [] -> zget_l R' [] kS8 = t_len st' - t_drop st' ->
      mpostL R_segs M0 M' rsL -> CM M' -> SM st' M' -> SP st' ->
      (t_huff st' <> 0 -> 0 <= t_next st' + t_huff st' < 1444) ->
      0 <= t_len st' - t_drop st' <= 15 -> 0 <= t_used st' < 65536 -> 0 <= t_huff st' ->
      realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x638)) (zupd R' []) M' MD) T) ->
  (forall st' R' M', it_loop_n X (Z.of_nat k) st = inr st' ->
      CR R' [] -> zget_l R' [] kA6 = 1 ->
      mpostL R_segs M0 M' rsL -> CM M' -> SM st' M' -> t_work st' = work1Ar ->
      (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st') j < 4294967296) ->
      realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x674)) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x470)) (zupd Rb l) M MD) T.
Proof.
  induction k as [|k IH]; intros st Rb l M0 M MD T HOK HCWL HLWL Hmx Hh HC HS HM HSM HP HPL KB KF.
  { cbn [it_loop_ok] in HOK. discriminate. }
  rewrite it_loop_ok_S in HOK. apply andb_prop in HOK as [TOK REST].
  (* s1 (zlib 1.4): the CODES fact of this step, and of the next state *)
  assert (HCW1 : ty = CODES -> tr_w st + 1 < 20).
  { intros Hc0. pose proof (HCWL Hc0) as Q. cbn [it_loop_cw] in Q. destruct Q as [Q _]. exact Q. }
  assert (HCW2 : forall st', it_step X st = ItCont st' -> ty = CODES -> it_loop_cw k X st').
  { intros st' E Hc0. pose proof (HCWL Hc0) as Q. cbn [it_loop_cw] in Q. destruct Q as [_ Q]. rewrite E in Q. exact Q. }
  (* s1 (p12, lext 203): the LENS fact of this step, and of the next state *)
  assert (HLW1 : ty = LENS -> tr_w st < 286).
  { intros Hl0. pose proof (HLWL Hl0) as Q. cbn [it_loop_lw] in Q. destruct Q as [Q _]. exact Q. }
  assert (HLW2 : forall st', it_step X st = ItCont st' -> ty = LENS -> it_loop_lw k X st').
  { intros st' E Hl0. pose proof (HLWL Hl0) as Q. cbn [it_loop_lw] in Q. destruct Q as [_ Q]. rewrite E in Q. exact Q. }
  eapply trip_s; try eassumption.
  - intros st' R' M' Hstep HC' HS' HPO HM' HSM' HP'. rewrite Hstep in REST.
    pose proof (HCW2 st' Hstep) as HCWn. pose proof (HLW2 st' Hstep) as HLWn.
    eapply (IH st' R' [] M0 M' MD T); try eassumption.
    + eapply mpostL_trans; eassumption.
    + intros st'' R'' M'' Hl. eapply KB. rewrite it_loop_n_step by lia. rewrite Hstep.
      replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. exact Hl.
    + intros st'' R'' M'' Hl. eapply KF. rewrite it_loop_n_step by lia. rewrite Hstep.
      replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. exact Hl.
  - intros st' R' M' Hstep HC' HS' L8 HPO HM' HSM' HP' B1 B2 B3. rewrite Hstep in REST.
    eapply KB; try eassumption.
    + rewrite it_loop_n_step by lia. rewrite Hstep. reflexivity.
    + eapply mpostL_trans; eassumption.
    + intros Hne. destruct (Z.eqb_spec (t_huff st') 0); [lia_std|]. cbn [negb] in REST.
      apply andb_prop in REST as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia_std.
  - intros st' R' M' Hstep HC' LA6 HPO HM' HSM' HW HTR. eapply KF; try eassumption.
    + rewrite it_loop_n_step by lia. rewrite Hstep. reflexivity.
    + eapply mpostL_trans; eassumption.
Qed.
End S7IT5.
End FXG.
