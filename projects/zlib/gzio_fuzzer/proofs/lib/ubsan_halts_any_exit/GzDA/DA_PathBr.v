(* SPDX-License-Identifier: MIT *)
(** * GzDA.DA_PathBr: the gz layer's deflate calls meet the widened path

    The source's bridge (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v, not in the gzio kit) shows that an invariant on the deflate
    state kept between calls, [DD /\ PATG2] and the sizes, gives the kit's path predicate at every deflate() call
    and is kept by it.  For gzio the invariant is [dinv]: the kit's [DD] (dwf /\ DX), gzio's pattern [PATG4] (a gzip
    stream: wrap 2, or -2 once its trailer is out; status GZIP / BUSY / FINISH), the sizes deflateInit2_(level,
    8, 31, 8, strategy) gives, and the stream's own fields in range (for [dcall_wf] at the next call).  The
    instance keeps [dinv d] inside its stream relation zrd, so deflate_spec needs no path premise:
    - [defl_pathg4_intro]: [DA_Stmt.defl_pathg4] at a call, the premise of [DA_Top4.deflate_in_g4] (proved, from
      [GzDA.Br_path.defl_pathg4_ok]);
    - [deflate_core_dinv]: deflate keeps [dinv], the kit's [ST] of the call, and [dpost_ok]'s call facts (proved,
      from [GzDA.Br_path.patg4_core]);
    - [deflate_core_all_in], [deflate_core_buf_error]: all input used when the output has room, and
      [deflate_core_live], [deflate_core_fin_all_in], [deflate_core_no_stream_error]: the "not finished" facts
      for zrd's flag; [dreset_live],
      [dinit_live] (proved);
    - [dinv_init] and [dinv_reset] (proved, the latter from [GzDA.Br_reset]): deflateInit2_ and deflateReset give
      [dinv]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model DA_Stmt Br_path Br_reset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Export Br_pat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require AI_Core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DA_PathBr () := KReplay.lz_vm "##1TC47Corelib4Init5Logic5proj1I!sA72eq00!s@,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeK!tE?2!sD=8positive!sKI3!uo83and!uRq>ds_lit_bufsize!t%b;!t%'afe9zstrm_okP!t~o;!s|&f_cs!s~o7ds_strm!zI=2!t=o9ds_w!yf$I!s|_4GzDA6Br_pat5PATG4!y4d=RefDeflSafeI12DD".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** [PATG4] and [dinv] are [GzDA.Br_pat]'s, re-exported here *)

Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  (** the state deflate() sees: the persistent state with the call's stream fields *)
  Let d0 := set_strm ds (cstrm_of_call zc).
  Let c0 := cstrm_of_call zc.

  (** [Br_path]'s premises at the call, as Section Api2 of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v states them *)
  Lemma br_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc HZC). Qed.
  Lemma br_DC0 : DC c0 d0.
  Proof. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0 c0; apply SV_entry; exact HZC]. Qed.
  Lemma br_D0 : dwf d0. Proof. exact (proj1 (proj1 br_DC0)). Qed.
  Lemma br_HIB : Forall (fun b => 0 <= b < 256) (zc_input zc). Proof. exact (proj2 (proj2 (proj2 HZC))). Qed.
  Lemma br_HWS : ds_w_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 HINV))). Qed.
  Lemma br_HHS : ds_hash_size d0 = 32768. Proof. ltac2:(KReplay.run1z (kr_t_DA_PathBr ()) [] "##&qp%1g0000g000KS1!s-$eS11g001Cp,2dsO1g002\S12g003:S13Q!s%Lg003_O1!s$=S14!s,%5O3S16g004DS17Q10Q!tR$4_!tR&Q12Q!sR$3g006:g007Og008g!sF&!s$$2S18g00:;S19!si+:V!si+!t3$:Q17Q16Q18O2S1;Q19g00;lS1<!sN+7Q1:Q1;O2S1=!sF%==!sC/!sP,=O2p,4HINVO3!s$%o").
Qed.
  Lemma br_HLBS : ds_lit_bufsize d0 = 16384. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HINV))))). Qed.
  Lemma br_P2g : P2g4 c0 d0 d0.
  Proof. split; [split; [exact br_DC0 | reflexivity] | apply PATG4_set_strm; exact (proj1 (proj2 HINV))]. Qed.

  (** discharge [Br_path]'s section premises of a lemma [H], in whatever order they come *)
  Local Ltac br_args H :=
    repeat match type of H with
    | ?A -> _ =>
        let A' := fresh "A" in
        assert (A' : A) by first [ exact br_HC0 | reflexivity | exact br_D0 | exact HFL | exact HAO | exact HIL
                                 | exact br_HIB | exact br_HWS | exact br_HHS | exact br_HLBS | exact br_P2g ];
        specialize (H A'); clear A'
    end.

  Theorem defl_pathg4_intro : defl_pathg4 (zc_input zc) flush (deflate_core d0 flush) d0.
  Proof. pose proof (defl_pathg4_ok (zc_input zc) flush c0 d0) as H. br_args H. exact H. Qed.

  (** deflate keeps [dinv], the kit's [ST] of the call, and the call facts of [dpost_ok] (next_in / avail_in
      against the input, the output accounting, the return code an int) *)
  Theorem deflate_core_dinv :
    dinv (fst (deflate_core d0 flush)) /\ ST (cstrm_of_call zc) d0 (fst (deflate_core d0 flush))
    /\ dpost_ok dwf d0 (fst (deflate_core d0 flush)) (snd (deflate_core d0 flush)).
  Proof.
    pose proof (patg4_core (zc_input zc) flush c0 d0) as H. br_args H. destruct H as [HS P].
    pose proof HS as [HDC HK]. destruct (KV_fields _ _ HK) as (Kw & Kh & Kl & _).
    pose proof (ST_DOK c0 d0 br_HC0 _ HS) as DK.
    pose proof (rc_core d0 flush) as RC.
    split; [|split; [exact HS|]].
    - split; [exact (proj1 HDC)|]. split; [exact P|].
      split; [rewrite Kw; exact br_HWS|]. split; [rewrite Kh; exact br_HHS|]. split; [rewrite Kl; exact br_HLBS|].
      exact (DOK_zstrm _ DK).
    - apply (ST_dpost c0 d0 br_HC0 eq_refl br_D0); [exact HS | lia].
  Qed.

  Theorem deflate_core_all_in :
    (snd (deflate_core d0 flush) = Z_OK \/ snd (deflate_core d0 flush) = Z_STREAM_END) ->
    Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core d0 flush))))) < zc_avail_out zc ->
    cs_next_in (ds_strm (fst (deflate_core d0 flush))) = zlength (zc_input zc).
  Proof. exact (AI_Core.ai_all_in ds zc flush HINV HZC HFL HIL HAO). Qed.

  (** Z_BUF_ERROR with room in the output and a stream not finished: deflate's rank test, so no input *)
  Theorem deflate_core_buf_error :
    snd (deflate_core d0 flush) = Z_BUF_ERROR -> ds_status ds <> FINISH_STATE -> 0 < zc_avail_out zc ->
    zc_input zc = [].
  Proof. exact (AI_Core.ai_buf_error ds zc flush HINV HZC HFL HIL HAO). Qed.

  Theorem deflate_core_live :
    ds_status ds <> FINISH_STATE -> flush <> Z_FINISH -> ds_status (fst (deflate_core d0 flush)) <> FINISH_STATE.
  Proof. exact (AI_Core.ai_live ds zc flush HINV HZC HFL HIL HAO). Qed.

  (** (ii): a finished result has used all the input, unless the stream was finished already and got input
      (deflate then returns Z_BUF_ERROR at its "no input after FINISH" test, reading nothing; gz_comp never makes
      that call: a pending reset runs before any deflate with input) *)
  Theorem deflate_core_fin_all_in :
    ds_status (fst (deflate_core d0 flush)) = FINISH_STATE -> (ds_status ds <> FINISH_STATE \/ zc_input zc = []) ->
    cs_next_in (ds_strm (fst (deflate_core d0 flush))) = zlength (zc_input zc).
  Proof. exact (AI_Core.ai_fin_all_in ds zc flush HINV HZC HFL HIL HAO). Qed.

  (** (iii): Z_STREAM_ERROR only from a finished stream called without Z_FINISH (the state check and the flush
      range pass by [dinv] and [HFL]) *)
  Theorem deflate_core_no_stream_error :
    (ds_status ds <> FINISH_STATE \/ flush = Z_FINISH) -> snd (deflate_core d0 flush) <> Z_STREAM_ERROR.
  Proof. exact (AI_Core.ai_no_stream_error ds zc flush HINV HZC HFL HIL HAO). Qed.
End Call.

(** (iv): deflateReset gives GZIP_STATE or INIT_STATE (for a gzio stream, GZIP_STATE) *)
Theorem dreset_live : forall ds, dinv ds -> ds_status (fst (deflateReset ds)) <> FINISH_STATE.
Proof.
  intros ds (HDD & P & _). rewrite (dreset_eq4 ds (df_status _ (proj1 HDD)) P). cbn [fst].
  rewrite rst_status. discriminate.
Qed.

Theorem dinv_reset : forall ds, dinv ds -> dinv (fst (deflateReset ds)).
Proof. exact dinv_reset_g4. Qed.

(** deflateInit2_(level, Z_DEFLATED, 31, 8, strategy)'s state, as the gd_init2 builds it
    ([RefDeflSafeI5b.dFg] over the gz layer's blocks and junk oracles; level -1 is 6 there) *)
Theorem dinv_init : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 ->
  dinv (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
Proof.
  intros b0 bw bp bh bb g0 gw gp gh gb cs lv strategy Hl Hs.
  split; [apply dFg_DD; lia|].
  split; [constructor; [left; reflexivity | left; reflexivity]|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  unfold zstrm_okP. repeat split; cbn; try unfold crc32_init; try unfold Z_UNKNOWN; lia.
Qed.

(** (iv) at deflateInit2_: [dinv_init]'s state is in GZIP_STATE *)
Theorem dinit_live : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  ds_status (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8) <> FINISH_STATE.
Proof. intros. change (ds_status (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8)) with GZIP_STATE. discriminate. Qed.
