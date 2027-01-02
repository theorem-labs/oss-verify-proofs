(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_pathi2.v md5                                  *)
(*              (       , BOBb G4 closure;                                (BOBb->BOBB, BOa->BOA, BOBgzDAB->BOBGzDAB), then        's                        and                        (map r2)): W5B/BOBB/Zg_defl_pathi2.v from live:BOBb/Zg_defl_pathi2.v, source md5                                 , live =                          *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeT ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeLF
  ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFast2 ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BoundFw
  ubsan_halts.Z.BoundSlow ubsan_halts.Z.BoundPat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeL1
  ubsan_halts.Z.RefDeflSafeL2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_fast_fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_defl_pathi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDA.Br_cf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma CF_ins_str : forall X str, CF (ins_str X str) = CF X.
Proof. intros X str. reflexivity. Qed.

Lemma CF_fst_hash : forall s, CF (fst (st_hash s)) = CF s.
Proof. intros s. unfold st_hash. destruct (MIN_MATCH <=? ds_lookahead s); [| reflexivity]. rewrite ins_str_eq. cbn [fst]. apply CF_ins_str. Qed.

Lemma CF_st_match : forall s hh, CF (st_match s hh) = CF s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| reflexivity].
  destruct (longest_match_ms s hh) as [ms E]. destruct (longest_match s hh) as [s' ml]. cbn [fst] in E. subst s'. reflexivity.
Qed.

Lemma CF_insl : forall X, CF (insl_st X) = CF X.
Proof. intros X. rewrite insl_eq, ins_str_eq. cbn [fst]. reflexivity. Qed.

Lemma CF_fast_insert : forall n s, CF (deflate_fast_insert n s) = CF s.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta. destruct (negb _); [rewrite IH|]; apply CF_insl.
Qed.

Lemma CF_st_noins : forall s, CF (st_noins s) = CF s.
Proof. intros s. reflexivity. Qed.

Lemma CF_st_ins : forall s, CF (st_ins s) = CF s.
Proof. intros s. unfold st_ins. cbv zeta. rewrite CF_set_strstart, CF_fast_insert. reflexivity. Qed.

Lemma CF_st_lit : forall s, CF (fst (st_lit s)) = CF s.
Proof.
  intros s. unfold st_lit.
  pose proof (tally_lit_facts s (arr_get (ds_window s) (ds_strstart s))) as (TK & _). cbv zeta in TK.
  pose proof (CF_tally_keep _ _ TK) as E.
  destruct (tr_tally_lit s _) as [t b]. cbv zeta. cbn [fst] in E |- *. rewrite <- E. reflexivity.
Qed.

Lemma CF_st_dist : forall s, CF (fst (st_dist s)) = CF s.
Proof.
  intros s. unfold st_dist.
  pose proof (tally_dist_facts s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as (TK & _). cbv zeta in TK.
  pose proof (CF_tally_keep _ _ TK) as E.
  destruct (tr_tally_dist s _ _) as [t b]. cbv zeta. cbn [fst] in E |- *. rewrite <- E.
  destruct (ins_cond _); [rewrite CF_st_ins | rewrite CF_st_noins]; reflexivity.
Qed.

Lemma CF_st_tally : forall s, CF (fst (st_tally s)) = CF s.
Proof. intros s. unfold st_tally. destruct (MIN_MATCH <=? _); [apply CF_st_dist | apply CF_st_lit]. Qed.

Lemma CF_flush_block : forall s last, CF (fst (flush_block s last)) = CF s.
Proof.
  (* B 1.4 (       ): the 1.4 FLUSH_BLOCK has three arms *)
  intros s last. unfold flush_block. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst];
    apply CF_flush_block_only.
Qed.

Lemma flush_block_bs : forall s last bs, snd (flush_block s last) = Some bs -> bs = (if negb (last =? 0) then finish_started else need_more).
Proof.
  (* B 1.4 (       ): a last block with nothing pending and no wrapper answers None *)
  intros s last bs. unfold flush_block. cbv zeta.
  destruct (_ =? 0); cbn [snd]; [| intros E; discriminate E].
  destruct (last =? 0); cbn [negb snd].
  - intros E. injection E as E. symmetry. exact E.
  - destruct (_ || _); cbn [snd]; intros E; [| discriminate E]. injection E as E. symmetry. exact E.
Qed.

Lemma CF_st_bflush : forall s b, CF (fst (st_bflush s b)) = CF s.
Proof.
  intros s b. unfold st_bflush. destruct b; [| reflexivity].
  pose proof (CF_flush_block s 0) as E. destruct (flush_block s 0) as [s' [bs|]]; cbn [fst] in E |- *; exact E.
Qed.

Lemma st_bflush_ret : forall s b bs, snd (st_bflush s b) = LRet bs -> bs = need_more.
Proof.
  intros s b bs. unfold st_bflush. destruct b; [| cbn [snd]; intros E; discriminate E].
  pose proof (flush_block_bs s 0) as R. destruct (flush_block s 0) as [s' [bs'|]]; cbn [snd] in R |- *; intros E; [| discriminate E].
  injection E as E. subst bs'. exact (R bs eq_refl).
Qed.

Lemma st_bflush_nobreak : forall s b, snd (st_bflush s b) <> LBreak.
Proof.
  intros s b. unfold st_bflush. destruct b; [| cbn [snd]; intros E; discriminate E].
  destruct (flush_block s 0) as [s' [bs'|]]; cbn [snd]; intros E; discriminate E.
Qed.

Lemma CF_st_fill : forall s flush, CF (fst (RefDeflFast6.st_fill s flush)) = CF s.
Proof.
  intros s flush. unfold RefDeflFast6.st_fill. destruct (_ <? _); [| reflexivity].
  destruct (_ && _); [cbn [fst]; apply CF_fill_window|]. destruct (_ =? 0); cbn [fst]; apply CF_fill_window.
Qed.

Lemma st_fill_ret : forall s flush bs, snd (RefDeflFast6.st_fill s flush) = Some (LRet bs) -> bs = need_more.
Proof.
  intros s flush bs. unfold RefDeflFast6.st_fill. destruct (_ <? _); [| cbn [snd]; intros E; discriminate E].
  destruct (_ && _); [cbn [snd]; intros E; injection E as E; symmetry; exact E|].
  destruct (_ =? 0); cbn [snd]; intros E; discriminate E.
Qed.

Lemma st_fill_nobreak0 : forall s, snd (RefDeflFast6.st_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s. unfold RefDeflFast6.st_fill. destruct (_ <? _); [| cbn [snd]; intros E; discriminate E].
  change (Z_NO_FLUSH =? Z_NO_FLUSH) with true. rewrite andb_true_r.
  destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L|L]; cbn [snd]; [intros E; discriminate E|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [snd]; [| intros E; discriminate E].
  exfalso. rewrite E0 in L. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L. lia.
Qed.

Lemma CF_st_body : forall s flush, CF (fst (st_body s flush)) = CF s.
Proof.
  intros s flush. rewrite st_body_eq2. pose proof (CF_st_fill s flush) as E1.
  destruct (snd (RefDeflFast6.st_fill s flush)) as [o|]; [cbn [fst]; exact E1|].
  unfold st_rest. rewrite CF_st_bflush, CF_st_tally, CF_st_match, CF_fst_hash. exact E1.
Qed.

Lemma st_body_ret : forall s flush bs, snd (st_body s flush) = LRet bs -> bs = need_more.
Proof.
  intros s flush bs. rewrite st_body_eq2. pose proof (st_fill_ret s flush) as R.
  destruct (snd (RefDeflFast6.st_fill s flush)) as [o|]; [cbn [snd]; intros E; subst o; exact (R bs eq_refl)|].
  unfold st_rest. apply st_bflush_ret.
Qed.

Lemma st_body_nobreak0 : forall s, snd (st_body s Z_NO_FLUSH) <> LBreak.
Proof.
  intros s. rewrite st_body_eq2. pose proof (st_fill_nobreak0 s) as NB.
  destruct (snd (RefDeflFast6.st_fill s Z_NO_FLUSH)) as [o|]; [cbn [snd]; intros E; subst o; exact (NB eq_refl)|].
  unfold st_rest. apply st_bflush_nobreak.
Qed.

Lemma CF_floop : forall fuel s flush, CF (fst (deflate_fast_loop fuel s flush)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush; [reflexivity|]. rewrite loop_step.
  pose proof (CF_st_body s flush) as E.
  destruct (snd (st_body s flush)); cbn [fst]; [rewrite IH; exact E | exact E | exact E].
Qed.

Lemma floop_ret : forall fuel s flush bs, snd (deflate_fast_loop fuel s flush) = Some bs -> bs = need_more.
Proof.
  induction fuel as [|f IH]; intros s flush bs; [cbn; intros E; discriminate E|]. rewrite loop_step.
  pose proof (st_body_ret s flush) as R.
  destruct (snd (st_body s flush)) as [| |bs']; cbn [snd]; [apply IH | intros E; discriminate E |].
  intros E. injection E as E. subst bs'. exact (R bs eq_refl).
Qed.

Lemma floop_noflush : forall fuel s ws hs, loop_ok ws hs fuel s Z_NO_FLUSH -> snd (deflate_fast_loop fuel s Z_NO_FLUSH) <> None.
Proof.
  induction fuel as [|f IH]; intros s ws hs HL; [exact (False_ind _ HL)|].
  rewrite loop_ok_S in HL. destruct HL as [_ HL]. rewrite loop_step.
  pose proof (st_body_nobreak0 s) as NB.
  destruct (snd (st_body s Z_NO_FLUSH)); [exact (IH _ _ _ HL) | exfalso; exact (NB eq_refl) | cbn [snd]; intros HH; discriminate HH].
Qed.

Lemma CF_deflate_tail : forall s flush, CF (fst (deflate_tail s flush)) = CF s.
Proof.
  intros s flush. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - pose proof (CF_flush_block s 1) as E. destruct (flush_block s 1) as [s' [bs|]]; cbn [fst] in E |- *; exact E.
  - destruct (negb (ds_sym_next s =? 0)); [| reflexivity].
    pose proof (CF_flush_block s 0) as E. destruct (flush_block s 0) as [s' [bs|]]; cbn [fst] in E |- *; exact E.
Qed.

Lemma deflate_tail_bstate : forall s flush, snd (deflate_tail s flush) = block_done -> flush <> Z_FINISH.
Proof.
  intros s flush. unfold deflate_tail. destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [| intros _; exact F].
  pose proof (flush_block_bs s 1) as R. destruct (flush_block s 1) as [s' [bs|]]; cbn [snd] in R |- *; intros E; [| discriminate E].
  exfalso. rewrite (R bs eq_refl) in E. discriminate E.
Qed.

Theorem CF_fast : forall s flush, CF (fst (deflate_fast s flush)) = CF s.
Proof.
  intros s flush. unfold deflate_fast. pose proof (CF_floop (lz_fuel s) s flush) as EL.
  destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in EL |- *; [exact EL|].
  cbv zeta. rewrite CF_deflate_tail, CF_set_insert. exact EL.
Qed.

Theorem fast_bstate : forall s flush, fast_safe s flush -> snd (deflate_fast s flush) = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros s flush (_ & HL & _). unfold deflate_fast.
  pose proof (floop_ret (lz_fuel s) s flush) as R.
  assert (NB : flush = Z_NO_FLUSH -> snd (deflate_fast_loop (lz_fuel s) s flush) <> None)
    by (intros F; rewrite F in HL |- *; exact (floop_noflush _ _ _ _ HL)).
  destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst snd] in R, NB |- *.
  - intros E. exfalso. rewrite (R bs eq_refl) in E. discriminate E.
  - cbv zeta. intros E. split; [intros F; exact (NB F eq_refl) | exact (deflate_tail_bstate _ _ E)].
Qed.

Section FEfast.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HFB : FB_CALL := FB_CALL_ok.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation FTI := (RefDeflSafeL2.FTI c0 s0).

  Lemma ftrip_fe_of_FTI : forall s, FTI s -> ftrip_fe s flush.
  Proof.
    intros s HF. unfold ftrip_fe, ftally_fe. intros Hnone. cbv zeta. intros Hbf.
    pose proof (RefDeflSafeL2.fill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & Emeas & Hl0 & Hfw & Hl1r & Ews1 & Hnone' & Hbrk & Hret & Hss1 & Hnc).
    set (s1 := fst (RefDeflFast6.st_fill s flush)) in *.
    destruct (Hnone' Hnone) as [Hl1 Hslack]. rewrite <- Ews1 in Hslack.
    pose proof (RefDeflSafeL2.hash_stage c0 s0 s1 HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
    set (s2 := fst (st_hash s1)) in *. set (hh := snd (st_hash s1)) in *.
    pose proof (RefDeflSafeL2.match_stage c0 s0 s1 s2 hh HF1 Hl1 HR Hlm) as MR.
    set (s3 := st_match s2 hh) in *.
    pose proof (RefDeflSafeL2.tally_stage c0 s0 s1 s2 s3 HF1 Hl1 HR MR) as TS. cbv zeta in TS. destruct TS as [(adv & TR & Hadv1 & Hadv2 & Hadv3 & Hadv4) Ebf].
    destruct (RefDeflSafeL2.trip_end c0 s0 HC0 s1 s2 s3 (fst (st_tally s3)) adv HF1 Hl1 Hslack HR MR TR ltac:(lia) Hadv3)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE7 & _).
    exact FE7.
  Qed.

  Lemma floop_fe_of_FTI : forall fuel s, FTI s -> floop_fe fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HF; [exact I|].
    rewrite floop_fe_S. split; [exact (ftrip_fe_of_FTI s HF)|].
    destruct (RefDeflSafeL2.fast_step c0 s0 flush HC0 HFB s HF) as [_ HC].
    destruct (snd (st_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.

  Lemma ftail_fe1_of_FTI : forall u, FTI u -> ds_lookahead u = 0 -> ftail_fe1 u flush.
  Proof.
    intros s HF Hl0. pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (RefDeflSafeL2.FTI_facts c0 s0 s HF) as (D & X & V & Sw & Sh & Sl & Hpl & Hml & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    unfold ftail_fe1, RefDeflFast6.tail_st.
    set (v := if ds_strstart s <? MIN_MATCH - 1 then ds_strstart s else MIN_MATCH - 1).
    assert (Hv : 0 <= v <= ds_strstart s /\ v <= ds_w_size s).
    { subst v. destruct (Z.ltb_spec (ds_strstart s) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia. }
    destruct (RefDeflSafeL2.DD_set_insert s v D X (proj1 Hv) (proj2 Hv)) as [Dst Xst].
    assert (DCst : DC c0 (set_insert s v)).
    { split; [split; [exact Dst| exact Xst]|]. apply (SV_strm c0 s); [reflexivity| exact V]. }
    assert (Hmst : dmode (set_insert s v) <> 0) by (change (dmode (set_insert s v)) with (dmode s); rewrite Hm; discriminate).
    split.
    - intros _. exact (DC_fb_entry c0 (set_insert s v) 1 HC0w DCst Hp Hmst ltac:(lia)).
    - intros _ _. exact (DC_fb_entry c0 (set_insert s v) 0 HC0w DCst Hp Hmst ltac:(lia)).
  Qed.

  Lemma ftail_fe_of_FTI : forall fuel s, FTI s -> lz_meas s < Z.of_nat fuel -> ftail_fe flush fuel s.
  Proof.
    intros fuel s HF Hmz. unfold ftail_fe.
    destruct (RefDeflSafeL2.fast_loop c0 s0 flush HC0 HFB fuel s HF Hmz) as [_ HR].
    destruct (snd (deflate_fast_loop fuel s flush)); [exact I|]. destruct HR as [HF1 Hl1]. exact (ftail_fe1_of_FTI _ HF1 Hl1).
  Qed.

  Lemma fast_fe_of_FTI : forall s, FTI s -> fast_fe s flush.
  Proof.
    intros s HF. split; [exact (floop_fe_of_FTI _ s HF)|].
    apply (ftail_fe_of_FTI (lz_fuel s) s HF). apply lz_fuel_meas.
    pose proof (RefDeflSafeL2.FTI_facts c0 s0 s HF) as (D & _ & V & _). unfold lz_meas. pose proof (df_look _ D). pose proof (sv_ain _ _ V). lia.
  Qed.

  Lemma fbs_of_FTI : forall fuel s, FTI s -> fbs_ok fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HF; [exact I|].
    rewrite fbs_ok_S. split.
    - pose proof (RefDeflSafeL2.FTI_facts c0 s0 s HF) as (_ & _ & _ & Sw & _ & Sl & _ & _ & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
      clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
    - destruct (RefDeflSafeL2.fast_step c0 s0 flush HC0 HFB s HF) as [_ HC].
      destruct (snd (st_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.
End FEfast.

Section PathProofG2.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
  Hypothesis HWS : ds_w_size s0 = wsG.
  Hypothesis HHS : ds_hash_size s0 = hsG.
  Hypothesis HLBS : ds_lit_bufsize s0 = lbG.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g2 (s : deflate_state) : Prop := ST s /\ PATG2 s.

  Lemma Hfl5b : 0 <= flush <= 5.
Proof. destruct HFL as [-> | [-> | ->]]; unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK; lia. Qed.

  Lemma P2g2_slf : forall s v, P2g2 s -> - 2 <= v <= 5 -> P2g2 (set_last_flush s v).
Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG2_slf s v P)]. Qed.

  Lemma P2g2_fp : forall s, P2g2 s -> P2g2 (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG2_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g2_facts : forall X, P2g2 X ->
    0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ din_tieg inp X
    /\ ds_hash_size X = hsG /\ wsG = 2 ^ ds_w_bits X /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_strstart X < 2^31
    /\ ds_w_size X = wsG /\ ds_lit_bufsize X = lbG.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X [[[[D XX] V] K] P].
    pose proof (sv_ain _ _ V) as A1. pose proof (sv_inlen _ _ V) as A2. pose proof (sv_nin _ _ V) as A3.
    rewrite HIN, arr_len_of_list in A2. unfold zlength in HIL, A2.
    pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. rewrite (c0_out _ HC0w) in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
    pose proof (KV_fields _ _ K) as (Kw & Kh & Kl & _). rewrite HWS in Kw. rewrite HHS in Kh. rewrite HLBS in Kl.
    pose proof (df_wsize _ D) as E1. pose proof (df_wbits _ D) as Rw. rewrite Kw in E1.
    assert (WB : wsG = 2 ^ ds_w_bits X) by exact E1.
    pose proof (df_look _ D) as L1. pose proof (df_sl _ D) as L2. pose proof (df_strstart _ D) as L3. rewrite Kw in L2.
    split; [lia|]. split; [lia|]. split; [split; [rewrite (sv_input _ _ V); exact HIN| exact HIB]|].
    split; [exact Kh|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact Kw| exact Kl].
  Qed.


  Lemma bf_g2 : forall X, P2g2 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := dblk2 X flush in
    run_compress_func X flush = r
    /\ BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush = Z_BLOCK)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * lbG)
    /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
    /\ (4 <= ds_level X -> slow_safe X flush /\ Z_defl_path.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g2_facts X PP) as (_ & _ & _ & _ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl5b]).
    cbv zeta. rewrite run_compress_func_dmode.
    destruct (PATG2_cases X D P) as [[M L]|[[M L]|[M L]]]; rewrite M.
    -
      rewrite (dblk2_stored X flush L).
      destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_stored|].
      split.
      { intros BD. destruct (sto_bstate X flush BD) as [N0 N4]. destruct HFL as [F|[F|F]]; [contradiction| contradiction| exact F]. }
      split.
      { intros _. split.
        + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
        + rewrite (df_pbs _ D), LBS. lia. }
      split; [intros C; exfalso; lia| intros C; exfalso; lia].
    -
      rewrite (dblk2_fast X flush L).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_fast|].
      split.
      { intros BD. destruct (fast_bstate X flush SAFE BD) as [N0 N4]. destruct HFL as [F|[F|F]]; [contradiction| contradiction| exact F]. }

      assert (HF : RefDeflSafeL2.FTI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [intros C; exfalso; lia|].
      split; [intros _ | intros C; exfalso; lia].
      split; [exact SAFE|]. split; [exact (fbs_of_FTI c0 X flush HC0 (lz_fuel X) X HF)| exact (fast_fe_of_FTI c0 X flush HC0 X HF)].
    -
      rewrite (dblk2_slow X flush ltac:(lia)).
      destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzDA.Br_cf.slow_frames_any c0 X flush
        FB_CALL_ok PRE M) as [ECF BD0].
      assert (BD : snd (deflate_slow X flush) = block_done -> flush = Z_BLOCK)
        by (intros HB; destruct (BD0 HB) as [N0 N4]; destruct HFL as [F|[F|F]]; [contradiction| contradiction| exact F]).
      split; [reflexivity|]. split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
      split; [intros C; exfalso; lia|]. split; [intros C; exfalso; lia| intros _].

      assert (HF : RefDeflSafeL5.STI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact SAFE|]. split; [exact (sbs_of_STI c0 X flush HC0 (lz_fuel X) X HF)| exact (slow_fe_of_STI c0 X flush HC0 X HF)].
  Qed.

  Lemma deflate_blocks_unfold2 : forall X,
    deflate_blocks X flush =
      if blk_cond X flush then
        (let '(s, bstate) := run_compress_func X flush in
         let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s in
         if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
           (if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s, Some Z_OK)
         else if block_state_eqb bstate block_done then
           (let s' := if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
                      else if negb (Z.eqb flush Z_BLOCK) then
                        let s := tr_stored_block s None 0 0 in
                        if Z.eqb flush Z_FULL_FLUSH then
                          let s := clear_hash s in
                          if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
                        else s
                      else s in
            let s' := flush_pending s' in
            if Z.eqb (cs_avail_out (ds_strm s')) 0 then (set_last_flush s' (-1), Some Z_OK) else (s', None))
         else (s, None))
      else (X, None).
Proof. intros X. reflexivity. Qed.

  Lemma P2g2_blocks : forall X, P2g2 X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g2 (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold2.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g2 X PP Hp Hst0) as (ER & POST & ECF & BD & _). rewrite ER.
    revert POST ECF BD. generalize (dblk2 X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG2_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG2 (set_status s1 FINISH_STATE)) by (apply PATG2_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g2_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      pose proof (BD eq_refl) as F5. rewrite F5. change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
      destruct (P2g2_fp s1 (conj HS1 P1)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g2_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [X0|X0]; [exact X0 | contradiction]|].
        intros F4. exfalso. unfold Z_FINISH, Z_BLOCK in F4. discriminate F4.
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g2_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
      + split; [exact (conj HS2 PP2) | intros E; discriminate E].
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_intror eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      assert (Pd2 : ds_pending (set_status s1 FINISH_STATE) = ds_pending s1) by reflexivity.
      assert (St2 : ds_status (set_status s1 FINISH_STATE) = FINISH_STATE) by reflexivity.
      revert HS2 P1f Pd2 St2. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2 Pd2 St2.
      cbn [fst snd]. split; [exact (conj HS2 PP2)|]. intros _. split; [rewrite Pd2; exact (Pfd eq_refl) | intros _; exact St2].
  Qed.





End PathProofG2.

Section Api2.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Context `{SZR : szR ds wsG hsG lbG}.
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG2 ds.
  Hypothesis HWS : ds_w_size ds = wsG.
  Hypothesis HHS : ds_hash_size ds = hsG.
  Hypothesis HLBS : ds_lit_bufsize ds = lbG.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.



End Api2.

