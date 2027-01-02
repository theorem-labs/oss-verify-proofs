(*         (Part D, ZD_P_SMALLS,           ): the P twin of                 (                           the image's modules and names; the hook / walk P twins of pc-inflate and mmap-port). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER C, the model facts of the success path.
   - [di_s5_ok]: all four arrays granted, the model's closing deflateReset is DeflInitLib.sLM over G0, with Z_OK.
   - [reset_twin]: the walk's deflateReset (ZdInitRsP.resetI runs deflateReset_m on the twin) is sLM over the grants'
     own bytes: deflateResetKeep overwrites the twin's pending_out and rebuilds strm->msg, so neither is read.
   - [sLM_facts]: what deflateInit2_stmtP's success post asks of the model state beyond its representation. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees Deflate DeflInitLib DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdInitCellP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitModelP ZdInitRepP.
Import ListNotations.
Open Scope Z_scope.

Definition zc0 : ZCall := mkZCall [] 0 zstrm0.

Lemma di_s5_ok : forall garb bit cs n wr wb9 ml lv st0,
  bit (ZdInitModelP.tk1 n) = false -> bit (ZdInitModelP.tk2 n) = false -> bit (ZdInitModelP.tk3 n) = false ->
  bit (ZdInitModelP.tk4 n) = false -> 0 <= wr <= 2 ->
  deflateReset (s_fin (ZdInitModelP.di_s5 garb bit cs n wr wb9 ml) lv st0 Z_DEFLATED)
  = (sLM (garb n) (garb (ZdInitModelP.tk1 n)) (garb (ZdInitModelP.tk2 n)) (garb (ZdInitModelP.tk3 n))
         (garb (ZdInitModelP.tk4 n)) (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
         (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) cs wr wb9 ml lv st0 Z_DEFLATED, Z_OK).
Proof.
  intros garb bit cs n wr wb9 ml lv st0 B1 B2 B3 B4 Hw.
  unfold ZdInitModelP.di_s5, ZdInitModelP.gr. rewrite B1, B2, B3, B4. cbv iota.
  (* rewrite, never convert: the kernel's conversion of the two deflateReset applications runs for minutes *)
  pose proof (deflateReset_sIF (garb n) (garb (ZdInitModelP.tk1 n)) (garb (ZdInitModelP.tk2 n)) (garb (ZdInitModelP.tk3 n))
                (garb (ZdInitModelP.tk4 n)) (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) cs wr wb9 ml lv st0 Z_DEFLATED Hw) as E.
  (* (C) setter-chain cure, proof only (s5,           ): E is used as stated. The goal's state is FOLDED into E's
     `sIF ..` by a local equation whose proof names the unfolded side (`eq_refl u`): the kernel then unfolds `sIF`
     and never `s_fin`; with `cbv .. in E` it converted the other way round *)
  match type of E with deflateReset ?f = _ =>
    match goal with |- deflateReset ?u = _ => assert (EU : f = u) by exact (eq_refl u) end end.
  rewrite <- EU. exact E.
Qed.

(** deflateResetKeep's RK0 chain overwrites pending_out and rebuilds strm from [cnorm] of the old one. Proved on a
    destructed record: converting the two chains over an unfolded sIF takes hours (every failed argument comparison
    unfolds sIF again). *)
Definition cnorm (st : cstrm) : cstrm :=
  cset_data_type (cset_msg (cset_total_out (cset_total_in st 0) 0) MSG_NULL) Z_UNKNOWN.

Lemma RK0_po : forall s x c, cnorm c = cnorm (ds_strm s) -> RK0 (set_strm (set_pending_out s x) c) = RK0 s.
Proof.
  intros s x c H. unfold RK0. cbv zeta.
  change (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm (set_strm (set_pending_out s x) c)) 0) 0)
                            MSG_NULL) Z_UNKNOWN) with (cnorm c).
  change (cset_data_type (cset_msg (cset_total_out (cset_total_in (ds_strm s) 0) 0) MSG_NULL) Z_UNKNOWN)
    with (cnorm (ds_strm s)).
  rewrite H. destruct s. reflexivity.
Qed.

Lemma reset_twin : forall body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B, 0 <= wr <= 2 ->
  deflateReset_m (ZdInitRepP.twinI body bW bP bH bB b0 bw bp bh bb (cs_init zc0) wr wb9 ml lv st0 B) zc0
  = (sLM (bor body) (bor bW) (bor bP) (bor bH) (bor bB) b0 bw bp bh bb (cs_init zc0) wr wb9 ml lv st0 Z_DEFLATED,
     zret_of_cs (ds_strm (sLM (bor body) (bor bW) (bor bP) (bor bH) (bor bB) b0 bw bp bh bb (cs_init zc0) wr wb9 ml
                            lv st0 Z_DEFLATED)) Z_OK).
Proof.
  intros body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw. unfold deflateReset_m, ZdInitRepP.twinI, deflateReset.
  set (SI := sIF (bor body) (bor bW) (bor bP) (bor bH) (bor bB) b0 bw bp bh bb (cs_init zc0) wr wb9 ml lv st0 Z_DEFLATED).
  assert (RK : deflateResetKeep (set_strm (set_pending_out SI (init_u64 (bor body) 32 0 - B)) (cstrm_of_call zc0))
               = (sTI (bor body) (bor bW) (bor bP) (bor bH) (bor bB) b0 bw bp bh bb (cs_init zc0) wr wb9 ml lv st0 Z_DEFLATED,
                  Z_OK)).
  { unfold deflateResetKeep. change (deflateStateCheck (set_strm (set_pending_out SI (init_u64 (bor body) 32 0 - B))
                                                         (cstrm_of_call zc0))) with false.
    cbv iota zeta.
    lazymatch goal with |- context [Z.ltb (ds_wrap ?x) 0] =>
      replace (Z.ltb (ds_wrap x) 0) with false by (symmetry; apply Z.ltb_ge; change (ds_wrap x) with wr; lia) end.
    cbv iota. unfold sTI. apply (f_equal2 pair); [apply (f_equal tr_init)| reflexivity].
    (* the chain is RK0 of the input (same terms over the same input); RK0_po drops pending_out and the msg *)
    match goal with |- ?X = _ =>
      change X with (RK0 (set_strm (set_pending_out SI (init_u64 (bor body) 32 0 - B)) (cstrm_of_call zc0))) end.
    unfold sRK. apply RK0_po. reflexivity. }
  rewrite RK. cbv beta iota. rewrite Z.eqb_refl, lm_init_LM. reflexivity.
Qed.

(** the twin before the reset: a legal state, and its five blocks *)
Lemma twin_check : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B,
  deflateStateCheck (ZdInitRepP.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) = false.
Proof. reflexivity. Qed.

Lemma twin_blks : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B,
  def_blks (ZdInitRepP.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) = [b0; bw; bp; bh; bb].
Proof. reflexivity. Qed.

(** the stream after the reset does not depend on the grants' contents *)
Lemma sLM_strm_eq : forall g0 gw gp gh gb g0' gw' gp' gh' gb' b0 bw bp bh bb cs wr wb9 ml lv st0 meth,
  ds_strm (sLM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 meth)
  = ds_strm (sLM g0' gw' gp' gh' gb' b0 bw bp bh bb cs wr wb9 ml lv st0 meth).
Proof. intros. rewrite !strm_LM. reflexivity. Qed.

(** srep_at with the gzhead pointer 0 holds for any gzhead table *)
Lemma srep_at_HA : forall m L HA HA' pv z ds S p, ds_gzhead ds = 0 ->
  srep_at m L HA pv z ds S p 0 -> srep_at m L HA' pv z ds S p 0.
Proof.
  intros m L HA HA' pv z ds S p G (ZS & PS & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj SH (conj _ R)))))). rewrite G. unfold ZRepP.gzh_addr. reflexivity.
Qed.

Lemma cfg_nice_range : forall lv, 0 <= lv <= 9 -> 0 <= cfg_nice lv <= 258.
Proof.
  intros lv H. assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9)
    by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute; split; discriminate.
Qed.

Lemma sLM_facts : forall g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 s,
  s = sLM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED ->
  0 <= wr <= 2 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> -2^31 <= st0 < 2^31 ->
  dsk_ranges4 s /\ dsk_legal s /\ dsk_sym s /\ ds_gzhead s = 0 /\ def_blks s = [b0; bw; bp; bh; bb].
Proof.
  intros g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 s -> Hw Hm Hl Hs.
  pose proof (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    as (_ & _ & _ & BSZ & _ & _ & _ & _ & _ & _ & MA & MT & SN & BV & _ & _ & _ & LF & _ & _ & _ & _ & NM & _).
  pose proof (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    as (_ & _ & LB & _ & _ & _ & SG & _ & _ & ST & GZ & _ & _ & _ & _ & PBS & _).
  pose proof (blks_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED) as (B0 & BW & BP & BH & BB).
  pose proof (cfg_nice_range lv Hl) as CN.
  assert (L0 : 0 < Z.shiftl 1 (ml + 6)) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  split; [unfold dsk_ranges4; rewrite SG, LF, NM, MA; lia|].
  split; [unfold dsk_legal; split; [unfold deflateStateCheck; rewrite ST; unfold rk_status'; destruct (wr =? 2); reflexivity|];
          (* r14c: last_flush -2, status INIT_STATE or GZIP_STATE *)
          rewrite MT, LF, ST, BV; try rewrite BSZ; (* r14d: block_start 0; r14e: bi_valid 0 *)
          unfold rk_status'; destruct (wr =? 2); unfold GZIP_STATE, INIT_STATE; lia|].
  split; [unfold dsk_sym; rewrite SN, LB, PBS; lia|].
  split; [exact GZ|].
  unfold def_blks. rewrite B0, BW, BP, BH, BB. reflexivity.
Qed.
