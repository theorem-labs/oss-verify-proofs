(*         (Part D, ZI_SD_P,           ): inflateSetDictionary on the PLAIN build as whole runs, machine only (any
   continuation Q), the twin of                ; composed from H_isdP (the function), H_updwinP / H_uwrunP (updatewindow)
   and CkCallDP (adler32):
   - [isd_se_runP] / [isd_data_runP]: the stream error and the data error, entry to return;
   - [isd_to_uwP]: the two accepting paths (raw; DICT with a matching check) from the entry to the updatewindow call;
   - [isd_uw_win_runP]: from the updatewindow call to the return, the window present;
   - [isd_uw_hookP]: from the updatewindow call to the window's zalloc through the hook (no window yet);
   - [isd_hook_den_runP] / [isd_hook_grant_runP]: from the hook's return to inflateSetDictionary's return.
   Every continuation is the caller-visible return: ra, sp, gp, tp and s0 .. s11 as at the entry, a0 the result, the
   other registers anything. Stack used below the entry sp: 48 (the function) + 32 (adler32) or + 48 (updatewindow); the
   statements keep H_isdRunU's 176-byte window. The plain registers differ from U's: s0 = strm, s1 = dictionary,
   s2 = dictLength, s3 = the state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkMathCrc CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require Import CkStmtDP CkCallDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_updwinU H_isdU H_uwrunU H_isdRunU.   (* image-free, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import H_updwinP H_isdP H_uwrunP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*           G10 speed:      step 1 *)
(*           (G10 speed,      step 2 /     (2)): lia over the context without its case splits (disjunctions, negations)
   and mod facts first; then with the negations; then with exactly ONE disjunction kept; only then the original
   whole-context lia. Clear only (a clear that fails, e.g. on a Section hypothesis a constant needs, is skipped), so the
   repeat always ends *)
Local Ltac clear_dm := repeat match goal with
  | H : _ \/ _ |- _ => clear H
  | H : context [Z.modulo] |- _ => clear H end.
Local Ltac clear_dnm := clear_dm; repeat match goal with H : ~ _ |- _ => clear H end.
Local Ltac dlia :=
  first [ solve [clear_dnm; lia]
        | solve [clear_dm; lia]
        | match goal with H : _ \/ _ |- _ => solve [revert H; clear_dm; intros H; lia] end
        | lia ].

#[local] Abbreviation mem := (word -> option byte).

Lemma isd_frame_transportP : forall sp W (m m' : mem) junk x1 x8 x9 x18 x19,
  isd_frameP sp m junk x1 x8 x9 x18 x19 -> munch W m m' -> wmono psegs m m' -> disjoint_from W (sp + -48) 48 ->
  isd_frameP sp m' junk x1 x8 x9 x18 x19.
Proof. intros. unfold isd_frameP in *. eapply rw_cells_transport; [eassumption| eassumption| eassumption| exact H2]. Qed.

Section IsdRunP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 256 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
  Hypothesis IMG : AddrP.img_hi <= lo.
  Hypothesis SIMG : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S.
  Hypothesis PVS : pv + 112 <= S \/ S + 7176 <= pv.
  Hypothesis CK : forall fx, @ck_libDP fx.
  (** zlib 1.4 (                 ): the state head's reqwrap word and padding (H_isdU.isd_cells) and the window
      block's padding (H_updwinU.uw_cells); no run writes them. The stream error piece takes 0 < dp (1.4's
      dictionary = NULL exit is not this run's) *)
  Variables (rqw : Z) (ipad pad : list byte).

  Let LO48 : lo + 48 <= sp. Proof. lia. Qed.
  Let LO96 : lo + 48 <= sp + -48. Proof. lia. Qed.
  Let SPH' : sp + -48 <= 2^47. Proof. lia. Qed.
  Let PVA' : pv + 112 <= lo \/ sp + -48 <= pv. Proof. lia. Qed.

  (** the cells the runs carry *)
  Definition isd_cellsP (m : mem) (za zf mode last wrap havedict flags dmax check : Z) : Prop :=
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m S (H_isdU.isd_cells pv mode last wrap rqw havedict flags dmax ipad check).

  Lemma isd_cellsP_transport : forall W (m m' : mem) za zf mode last wrap havedict flags dmax check,
    isd_cellsP m za zf mode last wrap havedict flags dmax check -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W pv 112 -> disjoint_from W S 48 ->
    isd_cellsP m' za zf mode last wrap havedict flags dmax check.
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros W m m' za zf mode last wrap havedict flags dmax check (C1 & C2 & C3 & C4) MU WM D1 D2.
    assert (DS : forall a n, pv <= a -> a + n <= pv + 112 -> 0 <= n -> disjoint_from W a n).
    { clear -D1. induction W as [|[x y] W IH]; intros a n H1 H2 H3; cbn in *; [exact I|].
      destruct D1 as [D D1]. split; [lia| apply IH; assumption]. }
    assert (DT : forall a n, S <= a -> a + n <= S + 48 -> 0 <= n -> disjoint_from W a n).
    { clear -D2. induction W as [|[x y] W IH]; intros a n H1 H2 H3; cbn in *; [exact I|].
      destruct D2 as [D D2]. split; [lia| apply IH; assumption]. }
    split; [|split; [|split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]).
    - apply DS; cbn; lia.
    - apply DS; cbn; lia.
    - apply DS; cbn; lia.
    - apply DT; cbn; lia.
  Qed.

  (** the stream error: wrap <> 0 and mode <> DICT; a0 = Z_STREAM_ERROR *)
  Lemma isd_se_runP : forall (Q : machine_state -> Prop) (m : mem) (dp len : Z) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP sp lo pv S m za zf mode last wrap rqw havedict flags dmax ipad check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    wrap <> 0 -> mode <> H_isdU.ISD_DICT ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 176, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       isd_cellsP m' za zf mode last wrap havedict flags dmax check ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0' t1' t2' x8 x9 (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until x31. intros PRE DPR LNR WNZ MND K.
    eapply (isd_enter_seP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact PRE| exact DPR| exact LNR| exact WNZ| exact MND|].
    intros m' junk z13 z14 z15 (MU & WM & MI & ST & FRM & C1 & C2 & C3 & C4).
    eapply (isd_exitP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact ST| exact MI| exact FRM|].
    intros ST'. apply K; [| exact WM| exact MI| exact ST'| split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]].
    eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in *. lia.
  Qed.

  (** the DICT path from the entry to the second adler32's return: a0 = adler32(1, dictionary) *)
  Lemma isd_dict_adP : forall (Q : machine_state -> Prop) (m : mem) (dp : Z) (bs : list byte) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP sp lo pv S m za zf mode last wrap rqw havedict flags dmax ipad check -> mode = H_isdU.ISD_DICT ->
    bytes_at psegs m dp bs -> 1 <= dp -> dp + Z.of_nat (length bs) <= lo -> Z.of_nat (length bs) < 2^32 ->
    (forall (m1 : mem) (junk : list byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch [(sp - 176, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -48) ->
       isd_frameP sp m1 junk x1 x8 x9 x18 x19 ->
       isd_cellsP m1 za zf mode last wrap havedict flags dmax check -> bytes_at psegs m1 dp bs ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                  (Z_to_bv 64 (adler32_z_model 1 (map bv_unsigned bs))) y11 y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 S)
                  x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ISD_RA_A2) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length bs))) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until x31. intros PRE MD BY DP1 DPL LEN K.
    set (len := Z.of_nat (length bs)) in *.
    assert (BYR : 0 <= dp /\ dp + len <= 2^64) by (pose proof (bytes_at_bound _ _ _ _ BY); subst len; lia).
    eapply (isd_enter_dictP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact PRE| lia| lia| exact MD|].
    intros m' junk z13 z14 z15 (MU & WM & MI & ST & FRM & C1 & C2 & C3 & C4).
    (* adler32(0, NULL, 0) *)
    eapply evt_cut.
    { unfold P_ADLER32. change AddrP.f_adler32 with DP_ADLER32.
      eapply (adler32_null_evt F fc (CK _) (Z_to_bv 64 P_ISD_RA_A1) (sp + -48) lo m');
        [exact ST| lia| lia| lia| exact MI| reflexivity]. }
    cbv beta. intros ms1 (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & E1 & MU1 & WM1 & MI1 & ST1).
    subst ms1.
    assert (BY1 : bytes_at psegs m1 dp bs).
    { eapply bytes_at_transport; [| exact MU1|]; [eapply bytes_at_transport; [exact BY| exact MU|]|]; cbn; subst len; lia. }
    eapply (isd_ad1P F fc sp lo pv S LO48 SPH PV SS PVA SA).
    (* adler32(1, dictionary, dictLength) *)
    eapply evt_cut.
    { unfold P_ADLER32. change AddrP.f_adler32 with DP_ADLER32.
      eapply (adler32_evt F fc (CK _) (Z_to_bv 64 P_ISD_RA_A2) (sp + -48) 1 dp len len lo bs m1);
        [exact BY1| reflexivity| lia| lia| lia| lia| rewrite Z.mod_small by lia; reflexivity| exact ST1| lia| lia| lia
        | intros _; lia| exact MI1| reflexivity]. }
    cbv beta. intros ms2 (t0b & t1b & t2b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m2 & E2 & MU2 & WM2 & MI2 & ST2).
    subst ms2.
    apply (K m2 junk t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b).
    - intros x Hx. cbn [outside] in Hx.
      rewrite MU2 by (cbn [outside]; split; [lia| exact I]). rewrite MU1 by (cbn [outside]; split; [lia| exact I]).
      apply MU. cbn [outside]. split; [lia| exact I].
    - eapply wmono_trans; [exact WM| eapply wmono_trans; [exact WM1| exact WM2]].
    - exact MI2.
    - exact ST2.
    - eapply isd_frame_transportP; [eapply isd_frame_transportP; [exact FRM| exact MU1| exact WM1|]| exact MU2| exact WM2|];
        cbn; lia.
    - eapply (isd_cellsP_transport [(sp + -48 - 32, sp + -48)]); [eapply (isd_cellsP_transport [(sp + -48 - 32, sp + -48)])| | | |];
        [split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]| exact MU1| exact WM1| cbn; lia| cbn; lia
        | exact MU2| exact WM2| cbn; lia| cbn; lia].
    - eapply bytes_at_transport; [exact BY1| exact MU2| cbn; subst len; lia].
  Qed.

  (** the data error: mode = DICT and adler32(1, dictionary) <> check; a0 = Z_DATA_ERROR *)
  Lemma isd_data_runP : forall (Q : machine_state -> Prop) (m : mem) (dp : Z) (bs : list byte) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP sp lo pv S m za zf mode last wrap rqw havedict flags dmax ipad check -> mode = H_isdU.ISD_DICT ->
    bytes_at psegs m dp bs -> 1 <= dp -> dp + Z.of_nat (length bs) <= lo -> Z.of_nat (length bs) < 2^32 ->
    adler32_z_model 1 (map bv_unsigned bs) <> check ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 176, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       isd_cellsP m' za zf mode last wrap havedict flags dmax check ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0' t1' t2' x8 x9 (Z_to_bv 64 (-3)) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length bs))) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until x31. intros PRE MD BY DP1 DPL LEN NE K.
    pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CKR).
    eapply isd_dict_adP; [exact PRE| exact MD| exact BY| exact DP1| exact DPL| exact LEN|].
    intros m1 junk y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI ST FRM CP BY1.
    pose proof CP as (_ & _ & _ & C4).
    eapply (isd_ad2_badP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact C4| apply H_isdRunU.adler_range| exact CKR| exact NE|].
    intros z13.
    eapply (isd_exitP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact ST| exact MI| exact FRM|].
    intros ST'. apply K; assumption.
  Qed.

  (** the two accepting paths, from the entry to the updatewindow call: raw (wrap = 0, mode <> DICT), or DICT with a
      matching check. At the call: s0 = strm, a1 = dictionary, a2 = dictLength, s3 = the state *)
  Lemma isd_to_uwP : forall (Q : machine_state -> Prop) (m : mem) (dp : Z) (bs : list byte) (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP sp lo pv S m za zf mode last wrap rqw havedict flags dmax ipad check ->
    bytes_at psegs m dp bs -> 1 <= dp -> dp + Z.of_nat (length bs) <= lo -> Z.of_nat (length bs) < 2^32 ->
    (wrap = 0 \/ mode = H_isdU.ISD_DICT) -> (mode = H_isdU.ISD_DICT -> adler32_z_model 1 (map bv_unsigned bs) = check) ->
    (forall (m1 : mem) (junk : list byte) (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
       munch [(sp - 176, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -48) ->
       isd_frameP sp m1 junk x1 x8 x9 x18 x19 ->
       isd_cellsP m1 za zf mode last wrap havedict flags dmax check -> bytes_at psegs m1 dp bs ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) y9 y10 (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length bs)))
                  y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ISD_UW) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length bs))) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until x31. intros PRE BY DP1 DPL LEN WD CKM K.
    pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CKR).
    assert (BYR : 0 <= dp /\ dp + Z.of_nat (length bs) <= 2^64) by (pose proof (bytes_at_bound _ _ _ _ BY); lia).
    destruct (Z.eq_dec mode H_isdU.ISD_DICT) as [MD|MND].
    - eapply isd_dict_adP; [exact PRE| exact MD| exact BY| exact DP1| exact DPL| exact LEN|].
      intros m1 junk y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI ST FRM CP BY1.
      pose proof CP as (_ & _ & _ & C4).
      rewrite (CKM MD).
      eapply (isd_ad2_okP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact C4| exact CKR|].
      intros z13. eapply (K m1 junk); eassumption.
    - destruct WD as [W0|MD]; [| exfalso; exact (MND MD)].
      eapply (isd_enter_rawP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact PRE| lia| lia| exact W0| exact MND|].
      intros m' junk z10 z13 z14 z15 (MU & WM & MI & ST & FRM & C1 & C2 & C3 & C4).
      apply (K m' junk); [| exact WM| exact MI| exact ST| exact FRM| split; [exact C1| split; [exact C2| split; [exact C3| exact C4]]]
               | eapply bytes_at_transport; [exact BY| exact MU| cbn; lia]].
      eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in *. lia.
  Qed.

  (** updatewindow at its window (+0x58, its frame carved) to inflateSetDictionary's return: the copy, havedict = 1,
      a0 = Z_OK (both the present window and the fresh grant end here) *)
  Lemma isd_uw_tailP : forall (Q : machine_state -> Prop) (m : mem) (dp : Z) (dcb bs junk : list byte) (wbits wsize whave wnext W : Z)
      (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 z18 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48 + -48) -> mem_inv psegs m -> isd_frameP sp m junk x1 x8 x9 x18 x19 ->
    uw_frameP (sp + -48) m (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) x20 ->
    isd_cellsP m za zf mode last wrap havedict flags dmax check ->
    rw_cells psegs m (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad W) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m dp dcb -> 1 <= dp ->
    0 <= wbits <= 23 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    Z.of_nat (length dcb) < 2^31 -> dp + Z.of_nat (length dcb) <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (Z.of_nat (length dcb) = 0 \/ W + 2 ^ wbits <= dp \/ dp + Z.of_nat (length dcb) <= W) ->
    (W + 2 ^ wbits <= S \/ S + 7176 <= W) -> (Z.of_nat (length dcb) = 0 \/ dp + Z.of_nat (length dcb) <= S \/ S + 7176 <= dp) -> (W + 2 ^ wbits <= pv \/ pv + 112 <= W) ->
    (forall (m' : mem) (wh' wn' : Z) (bs' : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       H_uwrunU.uw_out wbits wsize whave wnext (Z.of_nat (length dcb)) bs dcb = (wh', wn', bs') ->
       munch [(S + 24, S + 28); (S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       isd_cellsP m' za zf mode last wrap 1 flags dmax check ->
       rw_cells psegs m' (S + 68) (H_updwinU.uw_cells wbits (2 ^ wbits) wh' wn' pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) bs'] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48 + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 (dp + Z.of_nat (length dcb)))
               (Z_to_bv 64 (Z.of_nat (length dcb))) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17 z18 (Z_to_bv 64 S)
               x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until y31. intros ST MI FRM UF CP CUW WC BY DP1 WBR WSZ WHR WNR LEN DPL W0 WL WD WS DS WP K.
    set (len := Z.of_nat (length dcb)) in *.
    assert (BYR : 0 <= dp /\ dp + len <= 2^64) by (pose proof (bytes_at_bound _ _ _ _ BY); subst len; lia).
    assert (P2 : 1 <= 2 ^ wbits <= 8388608) by (apply H_uwrunU.pow2_wbits; lia).
    pose proof CP as (C1 & C2 & C3 & C4).
    assert (BY1 : bytes_at psegs m (dp + len - len) dcb) by (replace (dp + len - len) with dp by lia; exact BY).
    eapply (evt_cut psegs (fun ms => evt psegs Q ms)).
    { eapply (uw_from_winP F fc (sp + -48) lo pv S LO96 SPH' PV SS PVA' SA) with (bs := bs) (dcb := dcb);
        [exact ST| exact MI| exact UF| exact CUW| exact WC| exact BY1| reflexivity| exact WBR| exact WSZ| exact WHR| exact WNR
        | dlia| dlia| dlia| exact W0| exact WL| dlia| dlia| dlia|].
      intros m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 wh' wn' bs' UO MU2 WM2 MI2 ST2 CUW2 WC2.
      assert (C4' : rw_cells psegs m2 S (H_isdU.isd_cells pv mode last wrap rqw havedict flags dmax ipad check)).
      { eapply rw_cells_transport; [exact C4| exact MU2| exact WM2|]. unfold H_isdU.isd_cells; cbn [disjoint_from cells_size csize Nat.add]; lia. }
      eapply (isd_uw_okP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact C4'|].
      intros m3 MU3 WM3 C4''.
      assert (FRM3 : isd_frameP sp m3 junk x1 x8 x9 x18 x19).
      { eapply isd_frame_transportP; [eapply isd_frame_transportP; [exact FRM| exact MU2| exact WM2|]| exact MU3| exact WM3|]; cbn; dlia. }
      assert (ST3 : stk psegs m3 lo (sp + -48)).
      { eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]. }
      assert (MI3 : mem_inv psegs m3).
      { eapply (DP.U2Kit.mem_inv_munch _ m2 m3 MI2 MU3). intros x Hx. cbn [outside]. split; [dlia| exact I]. }
      eapply (isd_exitP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact ST3| exact MI3| exact FRM3|].
      intros ST3'. apply (K m3 wh' wn' bs'); [exact UO| | | exact MI3| exact ST3'| | |].
      - intros x Hx. cbn [outside] in Hx.
        rewrite MU3 by (cbn [outside]; split; [lia| exact I]).
        apply MU2. cbn [outside]. split; [lia| split; [lia| exact I]].
      - eapply wmono_trans; [exact WM2| exact WM3].
      - split; [| split; [| split; [| exact C4'']]];
          (eapply rw_cells_transport; [eapply rw_cells_transport; [eassumption| exact MU2| exact WM2|]| exact MU3| exact WM3|]); cbn; lia.
      - eapply rw_cells_transport; [exact CUW2| exact MU3| exact WM3| cbn; lia].
      - eapply rw_cells_transport; [exact WC2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
    cbv beta. intros ms' H. exact H.
  Qed.

  (** the window present: from the updatewindow call to the return, havedict = 1, a0 = Z_OK *)
  Lemma isd_uw_win_runP : forall (Q : machine_state -> Prop) (m : mem) (dp : Z) (dcb bs junk : list byte) (wbits wsize whave wnext W : Z)
      (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> isd_frameP sp m junk x1 x8 x9 x18 x19 ->
    isd_cellsP m za zf mode last wrap havedict flags dmax check ->
    rw_cells psegs m (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad W) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m dp dcb -> 1 <= dp ->
    0 <= wbits <= 23 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    Z.of_nat (length dcb) < 2^31 -> dp + Z.of_nat (length dcb) <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (Z.of_nat (length dcb) = 0 \/ W + 2 ^ wbits <= dp \/ dp + Z.of_nat (length dcb) <= W) ->
    (W + 2 ^ wbits <= S \/ S + 7176 <= W) -> (Z.of_nat (length dcb) = 0 \/ dp + Z.of_nat (length dcb) <= S \/ S + 7176 <= dp) -> (W + 2 ^ wbits <= pv \/ pv + 112 <= W) ->
    (forall (m' : mem) (wh' wn' : Z) (bs' : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       H_uwrunU.uw_out wbits wsize whave wnext (Z.of_nat (length dcb)) bs dcb = (wh', wn', bs') ->
       munch [(sp - 176, sp); (S + 24, S + 28); (S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       isd_cellsP m' za zf mode last wrap 1 flags dmax check ->
       rw_cells psegs m' (S + 68) (H_updwinU.uw_cells wbits (2 ^ wbits) wh' wn' pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) bs'] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) y9 y10 (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length dcb)))
               y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ISD_UW) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until y31. intros ST MI FRM CP CUW WC BY DP1 WBR WSZ WHR WNR LEN DPL W0 WL WD WS DS WP K.
    set (len := Z.of_nat (length dcb)) in *.
    assert (BYR : 0 <= dp /\ dp + len <= 2^64) by (pose proof (bytes_at_bound _ _ _ _ BY); subst len; lia).
    assert (P2 : 1 <= 2 ^ wbits <= 8388608) by (apply H_uwrunU.pow2_wbits; lia).
    pose proof CP as (C1 & C2 & C3 & C4).
    eapply (isd_uwP F fc sp lo pv S LO48 SPH PV SS PVA SA); [dlia| dlia| dlia|].
    eapply (uwP_enterW F fc (sp + -48) lo pv S LO96 SPH' PV SS PVA' SA); [exact ST| exact MI| exact C1| exact CUW| dlia| dlia| dlia|].
    intros m1 MU1 WM1 MI1 ST1 UF1 C1' CUW1.
    eapply isd_uw_tailP with (dcb := dcb) (bs := bs);
      [exact ST1| exact MI1| eapply isd_frame_transportP; [exact FRM| exact MU1| exact WM1| cbn; dlia]| exact UF1
      | eapply isd_cellsP_transport; [exact CP| exact MU1| exact WM1| cbn; dlia| cbn; dlia]| exact CUW1
      | eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| cbn [disjoint_from cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by dlia; dlia]
      | eapply bytes_at_transport; [exact BY| exact MU1| cbn; subst len; dlia]
      | exact DP1| exact WBR| exact WSZ| exact WHR| exact WNR| exact LEN| exact DPL| exact W0| exact WL| exact WD| exact WS| exact DS| exact WP|].
    intros m2 wh' wn' bs' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 UO MU2 WM2 MI2 ST2 CP2 CUW2 WC2.
    apply (K m2 wh' wn' bs'); [exact UO| | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact CP2| exact CUW2| exact WC2].
    intros x Hx. cbn [outside] in Hx.
    rewrite MU2 by (cbn [outside]; split; [lia| split; [lia| split; [lia| exact I]]]).
    apply MU1. cbn [outside]. split; [lia| exact I].
  Qed.

  (** no window yet: from the updatewindow call to the window's zalloc through the hook (zalloc(opaque, 1 << wbits, 1)) *)
  Lemma isd_uw_hookP : forall (Q : machine_state -> Prop) (m : mem) (dp len : Z) (junk : list byte) (wbits wsize whave wnext : Z)
      (zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> isd_frameP sp m junk x1 x8 x9 x18 x19 ->
    isd_cellsP m P_ZALLOC_HOOK zf mode last wrap havedict flags dmax check ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 0)] ->
    rw_cells psegs m (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad 0) ->
    1 <= dp -> 0 <= len < 2^32 -> dp + len < 2^64 -> 0 <= wbits < 31 ->
    (forall m1 : mem,
       munch [(sp - 96, sp - 48)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -48 + -48) ->
       isd_frameP sp m1 junk x1 x8 x9 x18 x19 ->
       uw_frameP (sp + -48) m1 (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) x20 ->
       isd_cellsP m1 P_ZALLOC_HOOK zf mode last wrap havedict flags dmax check ->
       rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m1 (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad 0) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (sp + -48 + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 (dp + len)) (Z_to_bv 64 len)
                  (Z_to_bv 64 0) (Z_to_bv 64 (2 ^ wbits)) (Z_to_bv 64 1) (Z_to_bv 64 P_ZALLOC_HOOK) y14 y15 y16 y17
                  (Z_to_bv 64 1) (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ZALLOC_HOOK) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 pv) y9 y10 (Z_to_bv 64 dp) (Z_to_bv 64 len)
               y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ISD_UW) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until y31. intros ST MI FRM CP OPQ CUW DP1 LN DPH WBR K.
    pose proof CP as (C1 & C2 & C3 & C4).
    eapply (isd_uwP F fc sp lo pv S LO48 SPH PV SS PVA SA); [lia| lia| lia|].
    eapply (uwP_enter0 F fc (sp + -48) lo pv S LO96 SPH' PV SS PVA' SA); [exact ST| exact MI| exact C1| exact C2| exact OPQ| exact CUW| lia| lia| lia| lia|].
    intros m1 MU1 WM1 MI1 ST1 UF1 C1' C2' OPQ1 CUW1.
    apply (K m1); [| exact WM1| exact MI1| exact ST1| eapply isd_frame_transportP; [exact FRM| exact MU1| exact WM1| cbn; lia]| exact UF1
             | eapply isd_cellsP_transport; [exact CP| exact MU1| exact WM1| cbn; lia| cbn; lia]| exact OPQ1| exact CUW1].
    replace (sp - 96) with (sp + -48 - 48) by lia. replace (sp - 48) with (sp + -48) by lia. exact MU1.
  Qed.

  (** the hook refused the window: updatewindow returns 1, mode = MEM, a0 = Z_MEM_ERROR *)
  Lemma isd_hook_den_runP : forall (Q : machine_state -> Prop) (m : mem) (e copy : Z) (junk : list byte) (wbits wsize whave wnext : Z)
      (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y9 y18 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48 + -48) -> mem_inv psegs m -> isd_frameP sp m junk x1 x8 x9 x18 x19 ->
    uw_frameP (sp + -48) m (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) x20 ->
    isd_cellsP m za zf mode last wrap havedict flags dmax check ->
    rw_cells psegs m (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad 0) ->
    (forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(S + 8, S + 12); (S + 88, S + 96)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       isd_cellsP m' za zf H_isdU.ISD_MEM last wrap havedict flags dmax check ->
       rw_cells psegs m' (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad 0) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0' t1' t2' x8 x9 (Z_to_bv 64 (-4)) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (sp + -48 + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 0)
               y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 1) (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_RA_ZA) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until y31. intros ST MI FRM UF CP CUW K.
    pose proof CP as (C1 & C2 & C3 & C4).
    eapply (evt_cut psegs (fun ms => evt psegs Q ms)).
    { eapply (uwP_za0 F fc (sp + -48) lo pv S LO96 SPH' PV SS PVA' SA); [exact ST| exact MI| exact UF| exact CUW|].
      intros m2 MU2 WM2 MI2 ST2 CUW2.
      assert (C4' : rw_cells psegs m2 S (H_isdU.isd_cells pv mode last wrap rqw havedict flags dmax ipad check)).
      { eapply rw_cells_transport; [exact C4| exact MU2| exact WM2|]. unfold H_isdU.isd_cells; cbn [disjoint_from cells_size csize Nat.add]; lia. }
      eapply (isd_uw_failP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact C4'|].
      intros m3 MU3 WM3 C4''.
      assert (FRM3 : isd_frameP sp m3 junk x1 x8 x9 x18 x19).
      { eapply isd_frame_transportP; [eapply isd_frame_transportP; [exact FRM| exact MU2| exact WM2|]| exact MU3| exact WM3|]; cbn; lia. }
      assert (ST3 : stk psegs m3 lo (sp + -48)).
      { eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]. }
      assert (MI3 : mem_inv psegs m3).
      { eapply (DP.U2Kit.mem_inv_munch _ m2 m3 MI2 MU3). intros x Hx. cbn [outside]. split; [lia| exact I]. }
      eapply (isd_exitP F fc sp lo pv S LO48 SPH PV SS PVA SA); [exact ST3| exact MI3| exact FRM3|].
      intros ST3'. apply K; [| eapply wmono_trans; [exact WM2| exact WM3]| exact MI3| exact ST3'| | ].
      - intros x Hx. cbn [outside] in Hx.
        rewrite MU3 by (cbn [outside]; split; [lia| exact I]).
        apply MU2. cbn [outside]. split; [lia| exact I].
      - split; [| split; [| split; [| exact C4'']]];
          (eapply rw_cells_transport; [eapply rw_cells_transport; [eassumption| exact MU2| exact WM2|]| exact MU3| exact WM3|]); cbn; lia.
      - eapply rw_cells_transport; [exact CUW2| exact MU3| exact WM3| cbn; lia]. }
    cbv beta. intros ms' H. exact H.
  Qed.

  (** the hook granted the window at W: updatewindow stores it (+0x50), then the copy (isd_uw_tailP) *)
  Lemma isd_hook_grant_runP : forall (Q : machine_state -> Prop) (m : mem) (dp : Z) (dcb bs junk : list byte) (wbits wsize whave wnext W : Z)
      (za zf mode last wrap havedict flags dmax check : Z)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48 + -48) -> mem_inv psegs m -> isd_frameP sp m junk x1 x8 x9 x18 x19 ->
    uw_frameP (sp + -48) m (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 pv) y9 y18 (Z_to_bv 64 S) x20 ->
    isd_cellsP m za zf mode last wrap havedict flags dmax check ->
    rw_cells psegs m (S + 68) (H_updwinU.uw_cells wbits wsize whave wnext pad 0) ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m dp dcb -> 1 <= dp ->
    0 <= wbits <= 23 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    Z.of_nat (length dcb) < 2^31 -> dp + Z.of_nat (length dcb) <= lo ->
    0 < W -> W + 2 ^ wbits <= lo -> (Z.of_nat (length dcb) = 0 \/ W + 2 ^ wbits <= dp \/ dp + Z.of_nat (length dcb) <= W) ->
    (W + 2 ^ wbits <= S \/ S + 7176 <= W) -> (Z.of_nat (length dcb) = 0 \/ dp + Z.of_nat (length dcb) <= S \/ S + 7176 <= dp) -> (W + 2 ^ wbits <= pv \/ pv + 112 <= W) ->
    (forall (m' : mem) (wh' wn' : Z) (bs' : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       H_uwrunU.uw_out wbits wsize whave wnext (Z.of_nat (length dcb)) bs dcb = (wh', wn', bs') ->
       munch [(S + 24, S + 28); (S + 68, S + 96); (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       isd_cellsP m' za zf mode last wrap 1 flags dmax check ->
       rw_cells psegs m' (S + 68) (H_updwinU.uw_cells wbits (2 ^ wbits) wh' wn' pad W) ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) bs'] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6') F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (sp + -48 + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 (dp + Z.of_nat (length dcb)))
               (Z_to_bv 64 (Z.of_nat (length dcb))) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 1) (Z_to_bv 64 S)
               x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_RA_ZA) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PVS CK.
    intros until y31. intros ST MI FRM UF CP CUW WC BY DP1 WBR WSZ WHR WNR LEN DPL W0 WL WD WS DS WP K.
    set (len := Z.of_nat (length dcb)) in *.
    assert (P2 : 1 <= 2 ^ wbits <= 8388608) by (apply H_uwrunU.pow2_wbits; lia).
    eapply (uwP_zaW F fc (sp + -48) lo pv S LO96 SPH' PV SS PVA' SA); [lia| exact CUW|].
    intros m1 MU1 WM1 CUW1.
    eapply isd_uw_tailP with (dcb := dcb) (bs := bs) (z18 := Z_to_bv 64 1);
      [eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; dlia]
      | eapply (DP.U2Kit.mem_inv_munch _ m m1 MI MU1); intros x Hx; cbn [outside]; split; [dlia| exact I]
      | eapply isd_frame_transportP; [exact FRM| exact MU1| exact WM1| cbn; dlia]
      | unfold uw_frameP; eapply rw_cells_transport; [exact UF| exact MU1| exact WM1| cbn; dlia]
      | eapply isd_cellsP_transport; [exact CP| exact MU1| exact WM1| cbn; dlia| cbn; dlia]| exact CUW1
      | eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| cbn [disjoint_from cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by dlia; dlia]
      | destruct (Z.eq_dec len 0) as [L0|L0];
        [subst len; destruct dcb as [|b0 dcb']; [split; [dlia| split; [cbn; dlia| intros i Hi; cbn in Hi; dlia]]| cbn in L0; dlia]
        | eapply bytes_at_transport; [exact BY| exact MU1| cbn; subst len; dlia]]
      | exact DP1| exact WBR| exact WSZ| exact WHR| exact WNR| exact LEN| exact DPL| exact W0| exact WL| exact WD| exact WS| exact DS| exact WP|].
    intros m2 wh' wn' bs' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 UO MU2 WM2 MI2 ST2 CP2 CUW2 WC2.
    apply (K m2 wh' wn' bs'); [exact UO| | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact CP2| exact CUW2| exact WC2].
    intros x Hx. cbn [outside] in Hx.
    rewrite MU2 by (cbn [outside]; split; [lia| split; [lia| split; [lia| exact I]]]).
    apply MU1. cbn [outside]. split; [lia| exact I].
  Qed.
End IsdRunP.
