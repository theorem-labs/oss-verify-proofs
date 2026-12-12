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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require CkMathCrc CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Ck Require Import CkStmtDP CkCallDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require H_updwinU H_isdU H_uwrunU H_isdRunU.   (* image-free, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import H_updwinP H_isdP H_uwrunP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_H_isdRunP () := KReplay.lz_vm "##qBI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3stkC:!sgT4D17b2DP5DPImg5psegsC56Stdlib6ZArith6BinInt1Z3add!w3>Z03!vfG1!u^Z3Mem7mem_invC;!u`\2Zi6H_isdP:isd_framePC<!sv_9!sv$RunP7I!s-%!t%$cellsP!udZ4Step8rw!sl%!w<@2!v+]U!u4%updwinU8u!t=4!zh82I!zhZCells4cell00K!sje5!zh<6to_nat!{0=pow!u[B!ze_8bytes_!tO>2le!~m25Logic3and!#5$?Z01!s_82or!#3h3!s@&eq00!tW>!ts=6of!vd$!#5N;length!#5-<prod00!z]a8H_uwrunU6uw_outK!t<A1!#6D_5munch!yM=sub!t-awmono!siZ6MState2MS!#8x`mkRC!#<D?7Z_to_bv!tva6ret_pcK!#;|B2!t5Z8PropExec7seg_rom!}g^>!}g'_bound!xo34Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_mod!sP&!sW'!|v<modulo!sF<>pow_po!tG'!~D84True!~F>:pow!sf+!u/4:ZM!s1';!s_%!v^$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#4p<uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!t@8!sI22!t?D3Op2!spG7!sIE1K!wPA1!x7<8B!um&!sH6!{D-CZ!sT$Checker_soundK!#;|:1!y-=bool!#=>-!sF81!tZA=!tZ0!sR6!{v&4find!#<3i:pow2_wbits!#B_e1!tda!#HV$U9!#GS'!#GRZExec3evt!#J5g8P_ISD_UW!sth7isd_uwP!|TI!#3+6!#7B:!}OE5Psatz06!sOK2!{6<3nat!sEC1!t5K4!~f>3Pol!sp8!u|;1!vwI1!x;a!#M:'P:uwP_enter!y6i;!z+%RA!z/d!tr,9uw!#R6&!ulm!}X%14!#S1r<!|/%_tail!t~e!t'&D!#U1'_transportP!#<LE6!#:AD4!smF!#KK`=disjoint_from!w6sD!#WA+!v:,!t~`B!#WL&!sv-!#<A68eq_ind_rI!#3N?0!#HL8Z2Nat2i!#Hj+5!sC$8PeanoNat3Nat3ad!sF@7add_0_rC!#;A^:!ub%size!vUa!#K:'!wMi7outside!#OB@;bv_unsigne!#A/83and01!x/83not!{dF7!#Kg75False!#Aj3!#L+-!|Ea;wmono!vk%!#5Nj7uwP_za!#7@k:P_UW_RA_ZA!ub`Fstk!yM,_!#37&!#g#^U2Kit=!#e6%_!#XV@6eq_dec!xV26Specif7sum!#GE$!y[3!}A$2lt!#TW]3mrd!se^2w!#J>+5Lists4List9nth_erro!#HT6;ZifyClasses7rew_iff!sMB5mkrel!#VD=6inj_l!#5}9iff_refl!t3Eapp!t3>8inj_succ".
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
    ltac2:(KReplay.run1z (kr_t_H_isdRunP ()) [] "#&1|p%1p%2p%3p%4p%5p'2p'3p'4g0000p-0pB1000g0017S1!s-$ZS11g0028S12Q!s%1g002]S13O1O1S14O1S15!s2%6O1S17O1S18O1S19g003BQ10Q11Q!sJ':O1S1;!t?%S1<g003dS1=g004BS1>Q!sG%?Q!s%&=!s%L9!s%}g004bS1@g005cS1Afap,2log006jS1Bp,2spg007GS1C!vH27eS1DQ!vK'EO1S1FO1S1GO1S1HO1S1IO2S1JO4g008JS1KQ1AfbO2g009M!t$$fcf_fPfMfLfKfJO8g00:]S1LfdfZfYfXfWfVfUfTfSfRO:g00<8S1MQ1AfeQ1Bp,1Sg00==S1N!tg'D!wT&!tc%OO2S1Pg00=[S1Qf`f_f^f]p,3padf\O6O4Q!su%ff]g00>lS1Rg00?LS!t$$@PS1Tg00ATS1Ug00B4S1VQ!t;&!un&WfaO2O1fc!uN$BQS1XQ1SO1O3!un$C1Q1Afgfffe!s6$D5S1Y!si$3O1fg!s[$DQS1ZQ1Yg00DlS1[fdO2S1\Q1Yfd!sQ$D!s%'!tE,]O1S1^O1S1_O1S1`O2!sq$EJS1ag00EdS1bQ1=fdQ1[O3Q!s3+VQ1WfeO2O3O2Q1ZQ!t5&!s9$!s70f!sx&F>S1cg00FZS1dg00G:S1eQ1:fkO2O1!sw%!ts1!y&,f!s,%gO1S1hO2S1iO2Q1YQ1BfmQ1dQ!so%lO2O1O2!z6$O2Q1cQ1[ff!sP+g!u'&kO2!sK-a!uI%!sl,oO2O1S1j!uf&a!sd&h!sd&lO2O2fp!s|+pQ1jO2fhO2!uo%!sV'i!sV&m!t<%1S!sX'p,1SQ!y~,2!wV'!s%2!ui&kO1S1lO1S1m!zL'!zR'nO2S1ofi!tF+!u>1q!u>%p!u>2rQ1p!t_0ofr!u23k!u2&o!vH&pv!u3,2pv!u4$mO1S1qO2S1r!vp%Q1<!#3m&?!#3@Nbg00GZS1sQ1s!sg%O2S1tQ1?O2S1ug00H:S1vp+01Cp+01Bp+01Ap+01@!uc+p+01FO2S1wO1S1xp+01E!s:%7g00IHS1yQ!sy$Q1y!t2%f@f?O4f>O4S1zO3g00IhS1{Q1R!sO$!sL&g00JkS1|p,2sp!w{12Q1^!wT/}O2S1~!sO$O4S20!sp2!xg/GO1S21O2S22!s=/kO1S23O2S24O4S25!sh4P!yT2H!tH$26O2S27O4S28!sY2!vC&B!s-&VQ1Wp+01D!x^$4Q1XQ1tO1S29O3!s$%p+01IfB!v-$KHS2:Q!w0%JfCO3Q!#6v$DO2S2;Q1@Q1AfE!|V$!ul+<Q1LfF!wq7f~!#4Z'|f{fzO:!#6/%G!uN$Q!tH$!tq,IO2S2=fFfE!#6b$!x@$!#6e,H!xL$!ue$SQ1TQ1U!sb,JO2S2>O1S2?fEO2Q!#6F,p+01Qg00LKS2@g00MLS2Af|g00NMS2BQ18!uA%2f{fzfEfDfCfyfxQ!sA$Q1[O2fBfAf@f?f>f=f<fwfvfuftfsfrfqfpfofnf;f:f9f8OOp,1Fg00O3f|O1p,2fcg00P8S2CQ19O1S2DfIg00PZS2EQ1AO1O7O1!#>4$!s+Mi203t6'pB1120i213t5!s3%1i223t4!s3%2i233t3!s3%3i243a7!s3%4i253a!sg&5i263a!sg&6i273a!sg&7i283a!sg&8i293a2!s3%9i2:3a1!s3%:i2;3t!s@&;i2<3t!s@&<i2=3t0!s3%=i2>3bs!s3%>i2?3wn!s3%?i2@3wh!s3%@i2A2m!s2%A!#50+t!#9#$=g00QbQ1A!wL&?O5Q1ZQ1YQ1[fvO2S2F!#4~%v!sb,u!#8r$!#9e,7O1S2GO2S2H!#:H%RlS2I!sV&!sn$JO1!s}%Q1dQ2JO1S2K!sP$SQS2L!}I+5O1S2MO2S2N!sU%!#6d,[Q!s@%O!s4%g00TBS2P!sb$2MO2O2!xC/S2Qg00TbS2R!#;\,_O1S2SO1S2TO2S2U!#;$$Q1WO2S2V!t5'T!#;A&!uZ&!sS%W!t/3X!uH'!sd$Yg00UJS2Zg00UfS2[!s`%f1O3pB0!y}$B2HapB012BS2\Q2YQ2!w2&Q!t'0!sF$]Q!u/$fwO2Q!th'fx!tg1fy!ul3!s{&!tK$fz!tJ,!tD%!tA0!sh%zO2S2^!tK1!tH%Q!x@%_!tL+!s7$!tM&2H!v'3`!tI/Q2G!tJ3S2a!uh1H!uh3b!tF&1hO2S2c!tF,1h!um,i!tF3d!tF01h!tF5e!um1i!tF3fQ2L!#='$!yv%g!z8'!#=K$!z-'Q2P!sL,!tT3hp-0!#9Z&Xg00VJS2iO1Q1>Q2iO1g00W6S2j!}$%WTS2kQ1=f2O2S2lf1g00X2S2mQ1=O1O4S2ng00XPS2o!s8$g00XnS2pg00YRS2q!s;'Z=S2rg00Z\S2sQ2sg00[<S2tg00[\S2uQ!sQ&Q2rQ!sG$Q!sB$\@S2v!sB7f4O6S2wg00\dS2x!se:]HS2y!u?%^3S2z!s1&VS2{!uu$3O2S2|Q!s4&!#GL%2S2}O3S2~g00_9S30g00_`S3!#42%`CS32!sV$WO2S33Q18O3S34O4g00`fS35O7S36O7Q2CQ2sO1Q2p!tm7Q!u+9Q!u#$Q!t1&!#<2$O2Q30Q2|O4Q!t+%!t&-u!t&\[O2S38!t$29Q36O7O8O8g00aF!sl,tO2S3:g00ahf0f2g00bZS3;g00c4S3<g00cTS3=O2Q1bQ!s6$d4f0f2O2Q3=O3dg00d`!tF%f1O3O4S3>i2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!|;$Fi2G4__x2!s4$Gi2H4__p!sB%H!{H-Zf!#I1&0f1O2S3?!~,$!#7N%!#@2%1O2!#9B+2O2S3@!s[&2f3O2S3A!s[&!|X/!}J$F!s+$G!s+$Hf0!}E&!#BT$!#F-/CO2O1!s?$f<fKO5i2I7__arith!uT$Ii2J7__sat97!s7$Ji2K!s7&8!s7$Ki2L!s7&9!s7$Li2M8!s7$100!s8$Mi2N!s8'1!s8$Ni2O!s8'2!s8$Oi2P!s8'3!s8$Pi2Q!s8'4!s8$Qi2R!s8'5!s8$Ri2S!s8'6!s8$Si2T4cstr!s4$Ti2U1H!s1$UQ1ZQ!#<{+f0O2Q!#<['e?fsQ3;Q1=Q2K!yC%1=f1Q2KO3S3BeQ3BQ!#<|'wO2S3C!#<|-3C!{t$2NQ2QQ2UQ2XQ2\Q!#9w'x!#9w-y!#8P+^!#9p={!#9pE{!xj0!sJ$_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2h!#6Y$Q!#6T-Q!#6D$!z@$DQ!#6'%!~x<!~3939!~6A2|Q30!~<'`O2!~3&O7S3E!#37'3EO8Q3:Q3>!}+%!|x%!|o%!|g%!|E%!vc&0!|7$f0!sw%!|4-!u@$FQ1Yf1!sB&!{|/f0p+01AfKO!z3%I!{9%!{-%!z{%!zo%!zc%!zW%!zK%!z?%!z3%!z#%!yw'V7heq_len!s7$V!t\,!}|%!wr&sO2S3G!~>%3G!#O+3!s%J7O1O1S3H!#T40!s$5S3IO2O2fDQ1LfyfofnfmflfkfjfifhfgO:!ts$MQ1Afz!#SX/lO!va$J!#LD$g00fQS3K!#KB$!#Dx$S3LO1!#L>+S3MO4!st72GO2S3N!#M5%!sj'fp!#G^$!#L}+!tX;!uk+DQ14!uS-2S3O!s{3o!s{5!sx%!#_;%gUS3!#?b$!v$%p,3rqw!v-%p,4ipadfhO:O4!~n&hdS3QQ1Af|Q2@Q2AfY!#N<&JO2S3Rfgff!#`^$!v8'2pvO2S3SfUfT!tc&zO2!s0&4O2fSfRfQfPfOfNQ3Lfa!#`M&f\f[fZ!#ak'Op,1F!s]%g00idO2S3Tp,2fcQ2Df{Q!#Nc+3f0!u\&|Q3JQ!wM1}Q!w@5s!vC1S3U!sX2!vu4r!vu:}p,1SQ!vp'qfpfo!vp&!v|&!vp%k!vp'!t4,~!tf6t!y$=~Q3OQ!tv%!s6%!tG0rfqfp!tG&!{I$!tG'l!tG%Q!x2$!~Q$!x5&]Q3R!xd$!w;$Q3SfYfX!tU&~!wu+8O2!#f%-Q3Lfefdfcfb!w}+!x8&!wu&!wh,p+01@!wk7!tT%!us5v!w[3V!uv-p+01B!uy$V!uy'!s9$!u|0uftfs!u|&!v0&!u|%o!u|&!st/C!xT6w!xT9!sU$!t80!t:$!t8&sfrfq!t8'pO:O4!w4,E!w4&aQ3R!w_$!vR$Q3Sf]f\!|?&!#?b$!tP&<O2!{k$!#jB%Q3L!#4U$ff!w?+!#jU&!w77D!w7;E!ud6y!ud=F!ud0yfxfw!ud&!up&!ud%sO:O4g00k2p,1F!tW$p,2sp!#\t&pvp,1Sp,4LO48p,3SPHp,2PVp,2SSp,3PVAp,2S!tA$Hp+01G!tK$f?fd!x/$!y~/!~}'Y!#7d-!v5$!#md%!#@D%!#CZ-EO2O1S3W!#@V'?Q3WO3S3XeS3YQ3XQ2IQ1wO1S3!#?6'xO2S3[!#@J4p!#cZ%3\!#@P'!u$$!#SL0!u@$!#O933]!#@`-p+01I!#Pi33^!#R10=!#Pi13_!#@b;!#@\5!#@RD!#Kj-!#KS?8g00l?S3`!#KM-a!#@3G!#I7+0O2S3b!#lr%1!#?r6QfX!#?r_T!#?[$Q!xF%3ZQ3[Q!#ZM+6O1S3c!#ET,Q!s4$!#Z7-3cO2S3d!#E`<Q3c!#Ea?!sb0!sC$!yZ7H!tS-!xx$!#G++>!tJ=p+01K!#G/D!sM$!#G2J!#NC,=Q1RQ2ig00lfS3eg00mRS3f!#SW$n;S3g!s1&dS3hQ!s%'g00oCS3i!#BF$jO1S3kO1S3lO2S3mQ!sf'obS3n!s1$10K!t:$C!#Tw&3oQ!t%$Q3kO2S3pO3!s6'iO2S3qO3O3g010lS3rO2!{L'O3S3s!#I/+jQ1=!s+1!#XK$f3!#IK%3O2S3tO4f3Q2lO4f1Q!#Xm+3u!#IcC!|+AQ30!#WF&!~}$v!|2+w!#V__2|g011XS3xQ!sz-y!szbQ3`Q31!u0$3Q11Q1g!#8I%!t,%z!t,Du!vBbE!#Le'S3{Q!#\&95O6S3|O7S3}!#Y?B!#N2F!ui26!ui-!#YA$O8!#4}B!#Wk&W4__x3!s4$W!#Wq3=Q3@!#S7&f3O3S3~Q1cf2Q1iO2S40!#N[+4O2S41f6O2S42Q1ZQ41Q1cf4Q3d!#Wl5!s+/!#Wx0W!#W~,p+01OQ1`!#W~1R!#W~&OfLf;f<fUfYO8!#6g]!#O[/!#6s6!#5L,3\Q3]Q3^Q!#:\<!#440!#4:+Q3e!#3H$Q!#3Q&!~y'jO2S43!s:1hQ3iO1O2S44Q3qO3S45O3S46O3Q!#3@0!#3=8kQ1=!w[%7f2!s5&5O2S48O4f1Q3tO4S49!#30_2~!{l-!$&%%2S4:!{t'4;!}2Z!|U=7O6S4<O7S4=!#3=`!u'%!v>$>Q30!|]02!#H|$4?!u?+@!t;azQ1=Q4:!#e8+3HO1S4AO2S4BO3S4CQ30Q4>!t>+D!#@WH2~!~h$4!s^+E!~YO!~Q%i2X4__x4!s4$Xi2Y4__x5!s4$Y!~m6!s%&YQ3?f!#Z;/!yr$F!~^%GQ1Yf5Q2WO!#d7&5Q!ud%Hf6!#>[%Bf4f5!#`5%!~{RX!s+$Y!#3/1MQ1`O2S4I!s3$!#I'+fJ!#Bj$RfW!#H~'LOO:!#36]!#3&%g012?!#JE'Q1J!#JC596p,4SPH'!#JD-4PVA'!#JE2,3pad!$&%%Ff?O2f?p!$$p2f}!#V<&13RO2S4J!#Js+Q3Sf`!#Jt-Q3L!#Jw:fTfSf9fP!#5<~!#4w-hQ3lO1S4KO1S4LO2S4M!sJ04KO2Q46O3S4N!#56I!#AG%2Q47O4S4Of1!#Aa4!s6$48f5!#AT+O4O4!#5KC!#AlY`Q3!#<s&!#36B3{!#KqJQ3`!#4\&^O2S4P!#=}&8O8!#4De2|Q4PO3Q30Q2}!u3Ka!sHC!#7Da4:Q30Q!#6~'!u]g}Q4B!u]%!#:>'!#BfCa!#BfG!#6|+Q!#BY+!#7&P!#6z$!#6rA2V!#B1$Q1[!#6d$R!#Mp/!#6f$1f5O2!#7?$c!#s_%!#7I+6O2f8O2Q1Yf6!#7C-6Q4AO2f7!sR%4RQ1cf6!#t+8!#7M^4!$6<,MO2!#7M1p+01If6fPfQ!#7O0<!#7Od!#5=r!#5@,4N!#4\%!#5Q94L!#|:$!s<%n!s+$oQ4MO!#Ct'pQ!#O{$!#5N3!#5P:!#5</4!#Ca%6O2O4f2Q!#Ce,!#X}C!#O4a}Q!#O/-!~qD!#D;t8O6S4S!#4^E!tkE!#CgC!#Bq-!#P?\~!vK'4E!#320!#34Zi2Z4__x6!s4$Z!#C6<=Q4F!#O-%2f6O3Q1YQ3Af4!~}/7O2f9O!$$3/!sF$Yf8!#34-8!#34$9!sa-Q1Bf7f8O2S4!$8&%4T!#3FP!#3LHZ!#3R/!#Ox,PO2O1S4U!#D%99f:fRfWfX!#3^->!#3^~!#3^Q!#[B,!#Z\D!}nE!#YJD!#XeD!#WNG!#;9-!{#R!#Vd33~Q40Q!#V:0!yZD!#V::4IQ!x|&fJ!xm$SfW!#Uy_!x`'1<Q!$NB3Q1|Q1J!|C$HO1S4VO2S4WQ1JO4Q29O3S4Xp+01Hf0O3Q!$Kx'If1!$Kx'2O2!$Ku%3!zw$Q1B!sx$IO2O4g014cQ1Jf4Q4JQ3Sfef^Q3LfqO8!#v8%5!#xr+!s6$6Q1Pg0165!t6$p!#nI0!$Ku1g017!sD$Pf7p+01N!|R%+01Lp+01Kp+01J!sn8!$Qy&Dp!$Md7f}!$M^$!#pz$!$KL5mQ4J!#Ke&!#|p&!sh$NfGO2O2Q3S!#s&,a!#pE,3f4g018e!$RS$!v|%O!u5%Kf{!t=+Zf6f5!#pR5MO2S4YO1S4ZO!#pU&GQ4ZO3S4[eS4\Q4[!$20'!t_$O2S4]O1S4^!#5G&dQ!s7%_O2S4`!#j68!s]$a!#j9/OO!#pj3PO2S4b!#pm14c!#jI2Q!#pm34d!#jL8QO2S4e!#pz14f!#pzZ!$@v91:BS4g!#;PT!#H^%!#KC&!#Xa%IO2S4hO3S4i!s9&!|T%jO3Q30g01:fS4k!s>$iQ4jO3S4l!#?_'!#Ji?iQ30Q4i!#dK'g01;I!sW7O5S4mO7!$3oH!$\v%Q1Bf0!u4&n!u%$Q1|Q!s1&!#;x$4nQ4n!s3$2Z!wZ$!#r}$,2spO1!#4?dg01;mS4oQ4XQ1JQ4VO3eO>f2g01=8!|%1!}cDY!|>$!uR&r!$b^'Y!#X$$pv!}K%!|]$4_!|H+HQ4_O3S4peQ4p!|E0OO2S4q!$;R-4q!$;R$!|<7O!#sL1P!|9+!{30!#sL5R!#sLHR!#sLX!#f;<43Q44!#I/5!#I,14O!#H_I!|]^!|W+qO2O3S4r!#RH1!#S$H!}7$s!$H,04t!#T/E!#I0R6O6S4u!#U0a!#dd$!#W\'S4v!#@@B!w#W!vi&!#4&$s!#4&%w!#I>'tO7Q4m!#A<&!#I;W!#I#4!$i\&0!x>$f!$Ip&Bf1!#3r%xf0!$69&41f5!sF+4!#Hj$3O2S4y!#4W-f3!sq$Q1|!sM%!sm%z!#6d%{!#4Y%zf3!#4X-!#HoN!#e^+VQ1`!#U4$V!$eQ+!$0D$;f`!#HJ$!#Bhei2[!#du$B012[!#e&%O1Q4oQ4X!$>g%qO3eQ!#=e$4^Q!#==14aQ4cQ4dQ!#;a<p-0!~j<46!#c,Al!#bp'47f3!#b`-!$GrY!#PoF!#a_$]!#z0'Q!|td!#3g2nO2!#_-;!#5,9!}Nx!#cE+!#>b$Q!}K-<!}Kfi2\4__p!$TZ$\!xx7!#S>&3O2!#S/%!}Y&n!}9%Q!}944VO2Q4{!#_m%!|tW!s+$\!$Tc%J!$f<'p+01U!#of%|!s3$!}1/1Sf_!#n+$!}3$9!}3e!|t'1S!#?X%Af0g01>]Q1A!#?[0!$oh,2?p+01LO!$oV,S4}fWf6f5g01?mS4~g01@KS50Q2?Q50!v]/p+01GQ1df0O1O2Q4!#W7&J!s?$O2S51!vr&i2]1n!w}$]Q4~!y<$>!ww'!ss/f0!sn'!sa-^1z!sa$^!#3>r!#?,4pQ45!#>z3S52!#a+7!#}\$!#3J&!#oS548!#3aG!|a@~!#y}053!#>7Y!#4XLf!#4X,<!#4Xg4>!#lXT!#4-W~!#>V+!#}w'4hO3Q4j!$0Z'Q4S!#49'S54!#m+c!#4:;!#}%&3O2Q4GQ1YQ4H!#`l'!#4/'!s8%|!#}#$1IO2!#Kn%f9!#4=XY!#4C-S55!#4F'!#Q<$Q!#4:3!#H[+UO2S56!sO$fXf_!#}&kQ1dQ2?O1g01@jQ2>!}}b!vx$!$DwS!#G6:7!#G6:3O!$kC-39!y=H!#Df'ZQ3bf1O2Q3F!w{4!$f_%56Q3IO2Q56fPO3!w,eO2O6g01AHQ2?Q3iO2g01Ah!w@$O6!#8l%!#8L$dg01BLQ4}O1O1O3eO:g01CT!#8w3!#\f$fVf6Q2IQ4Y!#PE'4Z!#P@:M!#P@1NO!#YS3OO2!#PJ@P!#PJ?!#Z6/!#P@@!}I6!#7q,!$6$D!#6kD!#|C,!#3QjQ!}j1X!#?3'T!#I;'T!}t/!#_',W!$<3&XfYf^!}vf!yL,NQ4ZO3eO9!$U/&!$YH&!$^G&fI!%71[Q1uQ!%6i$\p+0!yN%Zp+01Y!uT0_!uT'^!s4%7Q1zO3!#fy+!%4j'!%4@7!#?I&Y!zG,]O!%4@$!%48&fJfB!#g4&fKfCO3Q2;Q!%3e,!tm3!w1$!#qO&p+01Vp+01Up+01T!%3q6b!tJ,bO2!%3n0^!%3n2_Q!%3n7cO2O1!%3h2fbfIfHfGfF!%3E%!%360!%2z%f7Q19g01DdS57!vJ'0!v\Ha!v\&a!tW,e!v\2O3g01EiS58Q18!#Rj%4~Q1;fSf1O1Q1;!xY$;!$SN$lf2O1O3i2_1o!{^$_fRf1g01FSS59g01FnS5!$ik$YQ4WQ!s|%1O2S5;!#3Y$5;Q1J!tR$1Q2Z!#gy5iO2O1S5<O!#^T&cQ5<O3S5=eS5>Q5=!#^W/jO2S5?O1S5!$wZ$[Q1dQ5?O!tA$A!$s1:p+01kO2S5B!#5L/l!#5L4m!#5L2S5C!#5O2n!#gv35D!#^v8n!#^v2S5E!$sS@!#5b,!$sY2n!#<&Xg01GGS5F!#E\k!#C?%!#R5'}!#R5&!$4t,!$%4B!$[E,O7O6Q2w!#=[,!tzol!tgT!#ig,O6!#8xM!%#m/!#RA&|f0!v?$!%#Z$cf1!}$%g01GkS5G!y1%!$31-|Q4xQ4V!$3P'f2Q4x!}[$!sT'!#E39Hf0Q1ZQ!}C+22!}C&>O2S5H!}C&HQ24!}C%S5I!sV01PQ!sL/7!sL'J!sL/p+01o!sN/!#3u$o!{X+23O2S5K!sc$!~P%O2S5LO2S5MO2Q5H!%T?$=O4!#;6]!$PB5g01HHS5NO4Q57Q4XQ5;O2eO2fKf1O1f8f1Q59!v;1!#4N+!v1'!v-4!sI-!v-+O!v-3b!sN/!v-%!#97,fO2O2S5P!se'Q!v1&RO2Q!#54$5@Q!#4g75BQ5CQ5DQ!#39E!#3<tQ2w!s@;!}Un!#^`121!#3QX!sl23O2!$Z1-6S5SQ3|O7!#3i-S!~8PB!#PK4Zf2!~F-Bf0!u4$!~F+!s9&3!{p%!}s+!#gL%!s\+1!s\%!~J+!s9%!s\3!~Q;!#PL$f0Q5M!zw-~!}W-!%Kx%!z:%T!s7$1Sf=O5!}5q!|k$OQ5R!{:q!{=~!{=53|!{W~!{W:1O!{Wh6!{W4UQ4u!s2$!{Y-U!{YUi2`4__p!$c%$`!w[4!{j%f3!{o21O!{o56!{o3!#6r$!{q0!s^$!{q26!{qP!s+$`f0Q5LQ5IQ!{X/6!{XvQQ2Z!{Xt!#Rl0!{^3!#p/+!#{]F!{QT4u!s@<<!|,~!|,+|!{r]4:!{j2VQ4S!{j%!{l/V!$;uU!#8M$!{j$i2a4__p!$`B$a!w{:!{y%f4Q1Zf5!|'+!%E%$!{{,f2!{z3!{S&!{|'f1!{t1f!#8fIW!{y5!s+$af0!zo$J!|&'KQ5Hp+01of=!$l3s5N!$[8%!#Qz+!#Qq?bQ5P!#Q],!#CG&O6i2b2Hx!w6$bi2c1!s1%c!#VO,!#RzH`!#B{%`!#B{+d!vn$!#Rz-p+01ifIO3eg01Hd!$>n%ifQfIfOf5O6f4f3f2f1f0OJi2d3WC!#u=$di2e4CUW!s4%ei2f3CP!s3%fi2g3ST!s3%gi2h3MI!s3%hi2i3WM!s3%ii2j3MU!s3%ji2k2UO!s2$ki2l2t!$K-$li2m2t!$gJ$mi2n2t!zH%ni2o2t!#7N$oi2p2a7!s2$pi2q2a!sb%qi2r2a!sb%ri2s2a!sb%si2t2a!sb%ti2u2a!tR%ui2v2a!%M:$vi2w2t!s>%wi2x2t!s>%xi2y2t!#Re$y!s+$>!s+$?!s+$@i2z2m!s\%zO{i2{4CUW!s`%{i2|3C1!$#k$|i2}3UF!s@%}i2~3ST!s3%~i303MI!s3$30i313WM!s3%1i323MU!s3%2i332m!s2%3OiO^i342C!uV$34i352C!uV$35!#N@$n200100001012!s/$!#Ty%Ui362!xA%36!sR+1!sR;72C!tB%7!sR?2!sR$82P2pB2138i393BY!|C$39i3:3!%E{%3:i3;1K!sw$;i3<2WP!s2$<i3=2DS!s2$=i3>2W!s2%>i3?2WD!s2$?i3@2WL!s2$@i3A2W!ts$3Ai3B3DP!s?%Bi3C3LEN!s3$Ci3D3WNR!s3$Di3E3WH!s3%Ei3F3WSZ!s3$Fi3G3WB!s@%Gi3H3DP!uj%Hi3I2BY!s2$Ii3J2WC!s2$Ji3K3CUW!s3$Ki3L2C!u>%Li3M3FRM!s3$Mi3N2MI!s2$Ni3O2ST!s2$Oi3P3y3!t1%Pi3Q3y3!uA%Qi3R3y29!s3$Ri3S3y28!s3$Si3T3y1!s3%Ti3U3y1!{f$3Ui3V3y1!{g$3Vi3W3y1!{h$3Wi3X3y1!y9%Xi3Y3y1!y:%Yi3Z3y1!tC%Zi3[2y!tB%[i3\2y!t#%\i3]2y!s~%]i3^2y!s}%^i3_2y!u4%_i3`3x2!sW%`i3a3x2!sX%ai3b3x2!sY%bi3c3x2!tX%ci3d3x2!tX%di3e3x2!zM%ei3f3x2!t%%fi3g3x2!tr%gi3h3x1!ts%hi3i3x!v&&ii3j2x!s?%ji3k2x!s>%ki3l2!$t#$3li3m2!%#l$3mi3n2!%Y%$3ni3o5check!s5$oi3p4dmax!s4$pi3q5flags!s5$qi3r8havedict!s8$ri3s4wrap!s4$si3t4las!sB%ti3u4mode!s4$ui3v2zf!s2$vi3w2za!s2$wi3x1!y[%xi3y5wnex!sf%yi3z5whav!sg%zi3{5wsiz!s5%{i3|5wbit!ti%|i3}4jun!u<%}i3~2b!s@%~i403dcbpB0140i412d!t|$41i421m!s1$2i431Q!s1$3o").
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
    ltac2:(KReplay.run1z (kr_t_H_isdRunP ()) [] "#&O]p%1p%2p%3p%4p%5p%6p'2p'3p'4g0000p-0pB1000g0017S1!s-$ZS11g0028S12Q!s%1g002]S13O1O1S14O1S15O1!s4%6O1S17O1S18g003BQ10Q11Q!sG%S19O1S1:!t<%S1;g003dS1<g004BS1=Q!sG%>Q!s%&<!s%L8!s%}g004bS1?g005cS1@fap,2log006jS1AQ1Ap,2spg007GS1B!vH27eS1CQ!vK'DO1S1EO1S1FO1S1GO1S1HO2S1IQ!s-%JO4g008JS1KQ1@fbO2g009M!t0$fcf_fPfMfLfKfJO8g014cS1LQ1Ifdg00NMS1MQ17g013RO2S1NQ!s6$p,2pvO2S1Of?f7!s:'1SO2S1P!so%0:]S1Qfef[fZfYfXfWfVfUfTfSO:g00<8S1RQ1@ff!ud$1Sg00==S1S!u`'C!xP&!u\%TO2S1Ug00=[S1Vfaf`f_f^p,3padg00DlS1WO6O4Q!s{%gf^g00>lS1Xg00?LS1Yg00@PS1Zg00ATS1[g00B4S1\Q!tA&!vm&]fbO2O1fd!vE$BQS1^Q1YO1O3!ve$C1S1_Q1@fhfgff!s9$D5S1`!sl$3O1fh!s^$DQS1aQ1`Q1WfeO2S1bQ1`fe!sL$C!s%'!tC,cO1S1dO1S1eO1S1fO2!sl$EJS1gg00EdS1hQ1<feQ1WO3Q!s3+\Q1]ffO2O3O2Q1aQ!t5&!s9$!s70g!sx&F>S1ig00FZS1jg00G:S1kQ19flO2O1!sw%!ts1!z#,lO1S1m!s2%nO2S1oO2!uY$AfnQ1jQ!so%mO2O1O2!{6$O2Q1iQ1Wfg!sP+h!u'&lO2!sK-g!uI%!sl,pO2O1S1p!uf&g!sd&i!sd&mO2O2fq!s|+qQ1pO2fiO2!uo%!sV'j!sV&n!t<%1S!sX'p,1SQ!z&,2!wV'!s%2!ui$qO1S1r!un%s!zP'!zV'tO2S1ufj!tF+!u>1r!u>%v!u>2sQ1v!t_0ufs!u23l!u2&p!vH&pv!u3,2pv!u4$sO1S1wO2S1x!vp%Q1;!#4m&>!#4@Nhg00GZS1yQ1y!sg%O2S1zQ1>O2S1{g00H:S1|p+01Dp+01Cp+01Bp+01A!uc+p+01GO2O1p+01F!s4%7g00IHS1}Q!ss$Q1}!t+%f@f?O4f>O4S1~O3g00IhS20Q1X!sO$!sL&!wo/FO1S21O2S22!s=/rO1S23O2S24O4S25!sh4U!x\2G!w~$26O2S27O4S28!sY2!uK&A!s-&\Q1]p+01E!wf$4Q1^Q1zO1S29O3O3O3p+01JfB!u:$KHS2:Q1@p+01KfCO3Q!#6q$DO2S2;Q1?Q1@fE!{\$p,2spO4S2<Q1QfF!vw7p+01@!#3^'}f|f{O:!#56%G!uO$V!tK$!tr,JO2fFfE!#5l$!wL$!#5i,H!wX$!uc$YQ1ZQ1[!s_,KO2O1fEO2Q!#5D,p+01Rg00LKS2=g00MLS2>f}!#8O'spO2S2?f|f{fEfDfCfzfy!sD%Q1WO2S2@fBfAf@f?f>f=f<fxfwfvfuftfsfrfqfpfof;f:f9f8OOp,1Fg00O3S2Af}O1p,2fcg00P8S2BQ18O1S2CfIg00PZS2DQ1@O1O7O1!#>8$!s+Mi203t6'pB1120i213t5!s3%1i223t4!s3%2i233t3!s3%3i243a7!s3%4i253a!sg&5i263a!sg&6i273a!sg&7i283a!sg&8i293a2!s3%9i2:3a1!s3%:i2;3t!s@&;i2<3t!s@&<i2=3t0!s3%=i2>3bs!s3%>i2?3wn!s3%?i2@3wh!s3%@i2A2m!s2%!}O,fu!#8'$<g00e?fsg00bZS2E!#4X/vO2O1S2FO2!#9U%0Q2FO3S2GeQ2Gg00RlS2H!sS&wO2S2IO1!#;$$Q1jQ2IO1S2JO2g00SQS2K!}&+5O1S2LO2S2M!sU%!#5M,WQ!s@%N!s4%g00TBS2O!sb$!s@%PO2!x'/S2Qg00TbS2R!#:H,eO1S2SO1S2TO2S2U!#9l$Q1]O2S2V!t8'T!#:,&!#;,%!sS%W!t/3X!uK'!sd$Yg00UJS2Zg00UfS2[!s`%f1O3pB0!ye$B2HapB012BS2\Q2YQ2Z!tA'!t'/!sF$]Q!u/$fxO2Q!th'fy!tg1fzO2!tc1!s{&!tK$f{!tJ,!tD%!tA0!sh%{O2S2^!tK1!tH%Q1nO2S2_!tL+!s7$!tM'o!v'3`!tI/Q1n!tJ3S2a!tM1o!uh3bQ!wq,6O1S2cO2S2d!tN,2c!w^3!sH$e!tY3f!tY02c!tY5g!wC1e!tY3hQ2K!#<&$!yr%i!zN'!#<J$!zD'Q2O!sL/j!tW3k!|F$^g00VJS2lO1Q1=Q2lO1g00WTS2mQ1<f1O2S2ng00XPS2oQ1<!sE$XnS2pg00YRS2q!s;'Z=S2rg00Z\S2sQ2sg00[<S2tg00[\S2uQ!sQ&Q2rQ!sG$Q!sB$\dS2v!sB:]HS2w!~O%`CS2x!u$$WO2S2yg00_9S2zg00^VS2{!sA$3O2S2|O4g00`fS2}O7S2~Q!t,9Q!t$$Q2|Q2zQ!t%&fO2O4Q2}O7O7S30Q2BQ2sO1Q30O8g00aF!so,tO2S31g00ahf0f2Q2Eg00c4S32g00cTS33!#40$!s6$d4f0f2O2Q33O3dg00d`!uA%f1O3O4S34i2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!yI$F!sr$!#Hu&0O2S35Q1`f0!uG%2!sB,1O2S36Q1`f1!sB&!yp-Ff0p+01AfJO2i2G7__arith!t?$Gi2H7__sat97!s7$Hi2I!s7&8!s7$Ii2J!s7&9!s7$Ji2K8!s7$100!s8$Ki2L!s8'1!s8$Li2M!s8'2!s8$Mi2N!s8'3!s8$Ni2O!s8'4!s8$Oi2P!s8'5!s8$Pi2Q!s8'6!s8$Qi2R4cstr!s4$Ri2S7heq_len!s7$S!v4,!#?~$!#3w%sO2S37!#7|$37!#H$0!s%M6O1O1S38!#H30O1S39!s95:!#LA$1Imp,1Fp,2fcQ1I!#B;&pvp,1Sp,4LO96p,4SPH'p,2PVp,2SSp,4PVA'p,2SAfzfy!#Ah$Q1Afxf1O2f1!#@1+Q!#R^&K=O2S3;fefd!#R%%SfRfQfPfOfNfMf_f^f]f\!#RM'KfJfIfHQ!#<V$2J!#<G'1Q2JO3S3<eQ3<Q!#<B'xO2S3=!#<B-3=O1O2Q2MQ2QQ2UQ2XQ2\Q!#9:'y!#9:-z!#6C'!#8F/!#932|!#93E|!{F2BQ2dQ2fQ2gQ2hQ2_Q2`Q2aQ2bQ2iQ2kp-0!s%%!#H@&!s%8XQ2lg00lfS3>g00mRS3?!#4O$n;S3@!s1&dS3AQ!s%@g00oCS3B!xr%CO1S3DO1S3EO1S3F!y2'G!y=&2Q!t4$Q!t/$Q3G!s73C!s73AQ!t%$2S3H!s9'BO2S3IO3O3S3JO3O3g010lS3K!#GT$2lO1O3!#8Q-6S3L!s`$!s+$!#8]$4O2S3Mf2!s;%g00X2S3NQ1<O1f5!sJ&8O2O4O4f1Q!sf56O2f9Q!sX&O4f3!sD07!sD$!s2%9!sl%O4Q!#9m%Q2p!#7m8!s=:!#8C?yg00l?S3O!#8H&]O2S3P!#8K%!#8F'!t&YQ2zQ!#:/%CQ14!wN%Q!t&&S3R!t,,!snB3O!sn'dO2S3S!#::&8O8!tqmmO2S3T!uph!sw%qO2g011XS3UQ!t#hg00^3S3V!t2$|Q3SO3!u6-!#\l%2S3W!x,j3OQ2|!wu+X!suD!#@h7Q3Rg00\@S3Y!sE7f;O6!txFu!u7\!v;%DO2S3Z!v6+!tx:!tp9<O6!t8A!wX%3Z!|R'tO2S3[!wc$g00_`S3\!sG$PQ11Q2SO1O3S3]!#B?'!uu~!uu'4!#CV'!u[;=!wMH!{\FC!zE+^Q2zQ!u^+S3_!t,`!w'&W!w''SQ38O1S3`O2S3a!{p%3^!t;+b!t;,!x[:X!#G6C3OQ!x$,7O3S3c!w{,8!s$5Q31Q3!#By$C!#F+$!#E{$!#Es$i2T4__x2!s4$Ti2U4__x3!s4$Ui2V4__x4!s4$Vi2W4__x5!s4$Wi2X4__x6!s4$Xi2Y4__x7!s4$Yi2Z4__x8!s4$Zi2[4__x9!s4$[i2\4__p!#GA$\i2]4__p!tL%]i2^4__p!tL%^!#>0G!#@$'6!#@$&f8!#@#1!sF%9!#AO'9f:O3!s<$Af3f9O2f4!sb+4!#H]-:O2f>!s7&i!s7&S3dQ1af@!sf&:!|e$Q2W!#e,&aQ3dfBO2Q1`f:!s>$!sP+3`O2f;!sK'Q1if:Q2e!#T32!s+V12F!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^f0!u^$h!vs$j!#go%!#g,+3`O2!t|&!sK'P!sK'p+01BQ1fO2S3e!#e~/EO2O1f>!#a8+BO2S3f!#b[$,1S!#Gh%2spp,2lof}f7f;f<fDfEfK!#Gi%2PVp,3SPHp,2LOOF!#L_$!#LT$!#LI$!#L>$!#L2$!#K~$!#Kr$!#Kf$!#KZ$!#KN$!#KB$!#K:$!#K/$fBQ1;Q!#g9?!#JV'd!#J4+gO2S3hQ27O4Q29O3S3ifzf0O3Q2:Q1@!#Y4$!#d@%2Q1Ug0165!#bu&!#I}$fsO6O4g017Hf~f3f|f{fzfy!#cD7nfmflfkfjfi!#rp$fefdfcfb!#tP&f]f\Q3;!#u[4!#JZ$!#d]&!#Mc$O2!#Jj%Lg01LPQ1@Q3if}f3!wK$Q1JfKf2f1Q!#`I1{O2O1S3j!|W+5Q3jO3S3keS3lQ3k!#K'+|O2S3mO1S3n!#K-,!s7$oO2S3p!#K-5!sZ$q!~/,}O!#]E0~O2S3r!#Xt13s!#K>-p+01@!#ZO33t!#KD4!sP$O2S3u!#Z\13v!#KA-!#4',!#HQ$!#HO&!#Gb&!#H&%1!#G<%2O2S3w!#G;E!#9IE^Q!#=C%!#@|-x!#96Ag01:BS3y!#?/N4O6S3z!tbJ!#;,$26O2S3{!tm4|O7g01;I!sp7O5S3}O7!#:-B!#9~$!#8l$!wE-`Q1Af1Q1tO2!#Y9$~Q1aQ1gf!#7p&2!tc$f1O2S40O2Q2Z!#Y40!#5x,\f0!#51'log00JkQ1J!#xt%S41O2Q3h!#v6$!#U>&SAO4!#4#Q!#3g%g01;mS42Q3i!|m%41O3eO:g01Md!}-&fJf2!u\$!#XA&39O1S43f0!{j$f0!#X8KCQ1F!#Wj2!s$/S44!#Wv%FSS45g01FnS46!tH&3hf1!t@%1Q27O2O2O1!|G$!#x{$uQ43!#:n%!t]M2!#}u&D!tf?!tl'!$'d%O2!#4'2~O2O1S48!#4''8Q48O3S49eQ49!#4$'!~6'4:O1S4;!#4'+4:O!y1$<!#4$4!sZ+=!#4''p+01A!#4-'3f!#3|14>!#3|2C!#3|34?!#3|8CO2S4@!#3|14A!#3|9!#Wy%Q3>!#V?0FO2S4B!s:1DO2Q3HO3O3Q!#V4$!s`1!sU3EO2S4CQ!#Vr$Q!#Vf0!#Vh+!#U{/!#5E&2!#5E%3O2S4D!#VJ$!#V2&!#5QB!#4J9!#4+E2|!#5h+x!uH$!tN$E!#MU'!#G^?!sX%7O2!#4a/!#LSx4EQ2zQ!#RO,!uS@WQ!#X6'4!#M$+!#N={2zQ!#Q%+!#8a95O6S4F!tQ,g01GGS4G!tVl!x@+!un%3gO2S4HO3S4I!vYT!y4,{O3S4J!#:+&4KO7O6S4L!#LuF!#9m,U!#9s3<!$/U+0!#Ig$!#5_&47f0!#l2,43f!s3$if2!x:%!#Jl,4O2f5!s7,Af3!um&M!#KF%f4!s<%26O2S4N!#7N%GkS4O!#IsQ!#;#$p+01EQ1fO2!s0$f;p,1Sf9f:fNO7!#:kXi2_4SIMG!v@$_p,!s3$!y5$HHS4PO4g01DdS4QQ3if1O2ei2`2Hx!sU$`i2a1!s1%aO6g018ep,2sp!#;J&yfj!#FX'If2f1Q!#E'$3nQ!#D^13qQ3sQ3tQ!#C33!#P;3!#5Y'J!#581S4R!#592w!#dA+Mf3!#5$+O4S4S!#CXC!}C\!#WG%c!~X+S4T!}N;6O6S4UO7S4V!#W\h3[O3S4W!#WL04X!t'g^Q!#XN&!#DO+4Y!#XNC!#F9O!~>$Z!ubK!~}$[!ub$!#4,01HO2S4\O3S4!#^>+Q!#F+$!#3AUV!#3G%B012]!zT7!~q'3!#Vz$S4^!#FC'1tO2S4_!#<I$`!s=&4!#V:$2O2S4a!#Fv%8!sB+!#36$b!#3C$!uA%c!#Ay$Z!#VY9!#V/<!#Ui%!#GG&Q1IQ1SQ1GO1S4d!#G>%Q3e!#To%2lo!#GK%sp!#T^$A!#TS$9!#3eXQ42Q3iQ1IQ4dO3eO>g01>]S4e!#QY+Q1J!$8j$g00fQS4ffcO1!$8|%4fQ1P!s4-f!s30X!sN0O!s40NO1!$9I,!s$+S4gfH!#49i!#3v,!#3TD!~=E!}ZE!|z\!|_C!|Q/4]Q4\O3!|C~!|C'4^Q4`Q!{e1!{[$Q4c!{\$!{YlJQ!{Q~!{Q3JQ1jg01BLS4hQ4gO1O!#P,$Q!$R;$3Q1NQ1OfXfPQ1PfcO8eg01=8!#;{&!#[i4G!zn$!#@>%x!$I2-!$3G%!#Mr'3o!#Mc'6Q3oO3S4ieS4jQ4i!#Zh+}O2S4kO1S4lQ!#Mc+k!#Mc$m!#Ze5!sW$n!#Ze+~!#M]+u!#M]2o!#M]2A!#M]4p!#M]8A!#~|2S4q!#~s/!yO&!#ZU8w!#Kx-S4r!#K{~!#9Z&wO2O3S4s!#F^M!#=/$!#Ks7u!tvl!t`&!#;l&4H!~,+!~eG!tk/!#Z}L!wd'!#G|,w!#Z[$Q3~!#GJ%!sB'1!sB$!#;d$3g!z~$!#[#=f0!#g~'f9O3!}SYi2b3PVS!tz$bp,3PVSO1Q!#Zb&pvQ1wO3e!#8cR!zN72n!z9,u!z9{4dO2!#Bh$4I!xIIJ!xI7!xGAQ!#@g%!xA,4d!w}%0!w}'!s?'!#@?$t!#MP%!x6&!$:?$,1SO1!w{Y!wf'1S!#>|%!tR$!#>y,ft!$Pd4fxO2S4uO1S4v!$4K$!#>D&S4wfEf2f1g01?mS4xg01@KS4yQ4vQ4y!ub0uQ1jf0O!#ao&Q1`Q27fuO2S4z!uX&i2c1n!vH$cQ4!w\%u!vQ3uf0!sh'!s^-d1z!s^$d!sO,tQ4u!$Z61t!|#%jQ4iQ4lQ!#7A14nQ4oQ4pQ!#5{8!#5~?4DO4S4{!#Zv~Q3WO3S4|!#KM/Q3xO7S4}!#5Jw|!#5J,^!#5J/3|!{U&S4~!#@SN!vj-!{i+f1!#I+$Q1`Q4_!#V$,!#52'f2O2S50Q4M!sL&Nf1!#@W4!#@K1!|6%Q4@f~f9!#hfZi2e2W!#59$ef9O1Q1jQ4vO1g01@jQ4u!#FqUQ!#57A!#S@m!$&K&!$'[%51!#Pv052!#P@:3O6S53!#<8-!xTI!#[U'!$E+-f0O2S54!#:V$6!wu4!#m~%3fQ3:O2Q3ff=!#:0ZO2O6g01AHQ4vQ3BO2g01Ah!ww$O6!#5P$ft!x1$hQ4w!#Dt'g01O3f5Q1W!sX$OSS55!#wc'1WO3S56Q46Q56O1O2Q!sC+6!sC&7!sC$7O1Q!$md$5f~f}O4f0!sN&7!sN&8Q1=Q19!sL%p!$aQ'f0O4Q1i!#l4+1!$[$$!$kX'p+01C!sE,2!$k[1!$hv33O2O1S59!$hv1{!#E2$+01D!t$/DQ59O2f{O!$i%+!su14!su%:!su1!#^v$5:!#6`0p!$e3'!$i4\Q1{Q!$hl$Tp+01Sp+01Rp+01Q!tb,!$hi'VfGO7Q1~O3!$$,+!$g_'!$g57Q!u3&Q!#GM+UO2O2S5;O!$$5$O3O3S5!sS$ZfB!$$<&p+01[fCO3Q2;Q!$fh,!ts3p+01P!{b'p+01Np+01Mp+01L!$fq6Z!tV,ZO2S5=!$ft0V!$ft2W!$ft8[!$ft:bQ2=Q2>!tX$Q2?!t[,!$ff$p+01Kp+01JQ!$fa2p+01Ip+01!$h<$p!$lx&Ep!$iW:!$g#0Q2!s<$N!$f}%Q2CfIQ!$fk]pB112!s+%1!s+$!#AH$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!{k36!}J%!{h$!~C$!vo$Hf7O4i2f2L!te%fi2g1K!s1$gi2h2DS!s2$hi2i2WD!s2$ii2j3DPL!s3$ji2k3LEN!s3$ki2l2B!$3G$lf~!#3,+!$mS&^!%%5$5>!#360Q5>O2S5?O1S5@!#3=1BQ5@!#3155@!#4A%A!~},zQ3r!~}%C!#4#05@O2!$cM$!si%!s[-!xw$!t1&!~c1D!~cl!|i45!v3$UQ5>!~XRP!u$&P!|D,T!tu$!~U/!{4$Y!~U1Z!~U6!te3p+01O!~U/!|s%p+01K!~U7Y!tS,Y!$rH2U!~R3V!~R05=!~H9a!~H,M!~H&!tN%!~H,Jp+01I!~H8!~CM~!~E8M!~E~!~E}5AQ45!zu$W!uv$O2S5C!#t+'!s9$!{F$Q2eO2S5DQ4yg01P3S5Ef0Q5?O2S5F!zn$:g01PKS5GQ1@f?g01QJS5H!sk&IQ1jf1O1O2O1O3g01RHS5I!}s%f1O3O3!ur%i2m1i!ti$mS5JO2Q2HQ!~8%K!ts%!t[$S5L!$'#8FO2S5MQ2VQ5C!$7}-!xN$O!$A:1S5N!#\H2I!#\H35O!#\H8IO!#\H25P!#TuN!#Fd852!#EHMQ1<Q54!#E%1!$f=$OfUO2!#DrRQ45Q5DQ5JQ5KQ!w$25MQ5NQ5OQ5P!$_#:!$Gi6!$,2/g00ob!s-$10K!sE$B!#Hh%Q4BO3!$,W&CQ!$]0$Q!$]'8!#w-5!$\',5O2f4!$\I0!#wG+!$;v`QQ3UQ2y!#Xi'!#uRc2|Q3Q!$Nz%!$W\K!#Lu84TQ4Z!sdE!$Q<D!$PI-!#\&Hy!u8&!$P+'!$OxI!#Rt-!s+$!#lI$W!#M^0!s%/hQ1<f4!$JR,f1!x^$!$%v/5O2f!$l%$f5!$M/-5!#us$6!s7-1W!#5,%!#75E!$Li@!$&$+MQ1fO2!#=9%M!$K:+p+01Qf:f>f!$K,/;!}ZR!$K,-RQ5DeQ4yQ5Fg01RfS5QQ5Ef1Q3BO!#jk$jf1!#C:$2S5Rg01SMS5SQ4yQ1<Q5EQ1jQ1ig01T2f1!sS'!$;V&!#7R$Q3BQ1W!s;'!sn$TO<f0O4Q5RQ2Hf2O!$lP+f2!#P+$!#3B3!#7D'JO2!$;B/KO2!#7K2LO2S5U!wY1!#7K2M!$leD!#<~$!$lh3!#W-C!$9}/!$HJ2n!$9y0!#m3/5V!#3c_!$'j/EO2S5!~o'S5!$&E`5!$8F$!#4e353!}YJ!}A'35!$C8$1WO2f3!|/:\!#UJ%:Q!#>E$IQ!#>@'SQ1jf;!#>@&Q!#>;';!$>F$!sB$f8!#]@Pi2n5cstr!$yP$!$w{$Ri2o3Hi!s9%oi2p2Hi!u?$p!s+$mO4O!$\X$f!s+$g!s+$h!s+$!sN%j!s+$k!s+$lQ19Q1>!#KQ+!#DD$Q1XQ19f1f0O3!#KR1!s@%2f1O3!#Wl5F!sO33f2!sO%!#Wv=!sQ&4f3!sQ%S5Y!#X$1~Q4@!#L%$G!t</GQ5YO2f~!#X$:!t#&5f4!t#'Z!#X24HQ5Z!#LM4H!#LMk!~h$Vp+01Up+01T!tl3HfGO3S5[!#X?&YQ5[!#LfQT!uA&T!~{,X!#Lf1p+01]!#Lc0^!#Lc5!t{3p!{?%!#Lc+!#Lz,!#Lc6]!tP,]O2S5\!#Lf0Y!#Lf2Z!#X:8^!#X::e!#Lp+Q!#Lp%!t[%!#Lp+!#Z+$!#Lp7!#MC$p!#M='p!#M+?!#Ls7Q!#X:~!#X:~!#X:,!z7&7f6!}z'WO3Q5Q!sM,3A!#Xd%7O2S5]O1S5^O1S5_Q!%QH+Q!%J'$!sD%!#g2'O2!#Vw%aQ5SQ!#@g,O1Q1<f!#:o$a!s9-!#GV$TT!#A5%!#3y$1i2q1y!sR$q!sX&5_!sf0<!#vB$!tD+!s>%S5bQ5`O1S5cO1g01U2S5d!#>O%!s%&j!s%$!sp/!s1+4y!#>]+0!s{,Q5^Q5cQ!so%!sr+3!%BP$jQ5bg01UWQ5]Q5`!sg&5`O2O<O<Q1WQ1WQ!#?;+a!$,%'!wK&9f8O3O2S5e!#?P,Q5e!vh$!$,U'9O2S5f!sH0f!sH%!#?m6L!#?m1M!#?m4NO2!#?j@O!#?jHO!#?jU!#?1D5!$Apf5WQ51O3!#LC8!#>\W!{\&f1!{S2!#>l@_Q1@fKp+01U!xb&BfA!#<E$!#bZ&AO2O1f7!#ttU!#>Q'r2L!#~o$r!u,$!#>:Gi2s4dcb'!s4$si2t2b!x[%t!}=$2i2u1li2v1bn10112u0102012112v12ufGfAf@f=f;f9f0O!$tc$ff0O1Q46Q58!}8$CT!$#`$p+01Af6p!#\N%Gf5!#=E+48!#=+4@Q48!#=+4@!#=+%4;Q!$\q14=Q4>Q4?Q!$[J0!~W-!zD2!#}aD!#FOE!#R5K!#~UWW!zz0S5gQ4!t9F!$V]95gO6!sa+4~!#QxR!vg,36!x$+f2!x#/50f!$c^&Af3!$h2$1!#A}&!sU$3!sU%!$T7&!#~B/3!$Tm$Af5!$/N05!$h_$3O2!$?~M!#~Y%!|o'p!#CW%1p+01If7f8f9O6!|yRR!|[%f;!$4r'!ze'3eO9!{c,i2w1si2x1en200112w00021112x1112c!ss$wfC!%X|1!#?S%f7!#EIe!#@q2!v#0N!v#'M!s4%!#EAPH!#G\+U!#E7/fF!#E4+fG!#E15!#BV7!#E1-!#BY,!#E16!#wu,Q!#jn2M!#E-2N!#E-8R!#E-6fPfIfHfGfF!%]o%!w_<8Q4QQ5Bg01EiS5hQ1!$]M&4xQ1:fO!#W5$:!#P0$!#c/$[f2O1O3i2y1o!y:$yfNf1Q45Q!$mE,Q!sr%1O2S5i!#=C$5iQ27O2S5jO!$mT%!$l80p!#IZ%1S5k!|n+QQ5kO3S5leS5mQ5l!$l>/YO2S5nO1S5o!#?,,n!$+g$p!%EN:p!#zT&q!#?9/[!#?94\!#?92S5r!#?<2]!#hM4s!#??/5\!#hC2t!%EZ0!#eq-!%Ef+!#82:r!$0DY3z!#bg;!$f;{1T!$?E&!#9L+!$eR%5uQ4FO7O7S5v!#7j+L!$xROB!$Ow4af!#b6$!$dx&0!tR$!$tj+4!$;T%!#7U%!#7&$S5w!sX,1Q3g!#c#&if2!s9%26!sN%x!sb-!#7O9!$PC,a!{w+p+01^!{y&>O2S5!%^p%5y!#4&%^!z3,bO2S5!#zY%!|5$O2S5{!|j,22Q!se-24!sN%S5|Q5yp,1Sf=O5S5}!#8YQ!%/3AQ4PO4Q4QQ3iQ5iO2eO2fKf1O1f8!~Y222Q!~O/!tm&!v'/Q1U!sI%!~g%S5~!vI3Q!si/5;!uX&60!v'%61O2Q!~k%5oQ!~F85qQ5rQ5sQ!|zF!|ws!|]}21!|]5!#BMCO!sl43O2!$Z6,O6S62Q3z!#Bd,62!%&iY!}/021!}//!s9%3!#Fk&!}6'!#lv,!|v$1!}15!sZ3!}-;!}$1!y{$!|5-!%$B%S63Q5{O2!|:,4!|7s5Q5~Q61!z`n!zc_!#6\,5u!#6\a!#5}01T!wr&!#5lMQ!#4Ft5Q!~v$!w5q!#ty0!#M}T!~x:F!s@<U!#3T~!#3T%!%ig$!$|/Y^!#3914Q4Z!%O2164!$|9U!y|%B!%Hd:af3Q1af4!#3b'!$MQ$!#3Z+f2!#3Y25!s7&!sU%1!#3U0f!#3TIU!zt/!s+$^f!y}$63Q5|Q5zQ5yp+01^f=!${xS!#<YFO4!#<]$5<!#<]&O!%L~$`!s+$a!#LJJO!#?F%O!#?F+SO!#je4XfIO3eg01Hd!#jh%XfMfIfKf5O6f4f3f2f1f0OJi2z3WC!#a|$zi2{4CUW!s4%{i2|3CP!s3%|i2}3ST!s3%}i2~3MI!s3%~i303WM!s3$30i313MU!s3%1i322UO!s2$2i332t!uh$33i342t5!s2$4i352t4!s2$5i362t3!s2$6i372a7!s2$7i382a!sb%8i392a!sb%9i3:2a!sb%:i3;2a!sb%;i3<2a!tR%<i3=2a1!s2$=i3>2t!s>%>i3?2t!s>%?i3@2t0!s2$@pB012>!s+$?!s+$@i3A2m!s\%AO{i3B4CUW!s`%Bi3C3WM!s3%Ci3D3MU!s3%Di3E2m!s2%EObi3F2P2pB213Fi3G3!%n{%3!%&<$gi3H2WP!sS$H!s8$!#^M$e!s+$ii3I2WL!sD$Ii3J2W!ty%J!sD$!#^k%i3K3WNR!s?$Ki3L3WH!s3%Li3M3WSZ!s3$Mi3N3WB!s@%Ni3O3DP!tr%!wl$2li3P2WC!s8$Pi3Q3CUW!s3$Qi3R2C!tp%Ri3S2U!~Y$3Si3T3FRM!s3$Ti3U2MI!s2$Ui3V2S!~x$3Vi3W3y3!t7%Wi3X3y3!u9%Xi3Y3y29!s3$Yi3Z3y28!s3$Zi3[3y1!s3%[i3\3y1!x|%\i3]3y1!x}%]i3^3y1!x~%^i3_3y1!y#%_i3`3y1!y$%`i3a3y1!x3%ai3b3y1!t]%bi3c2y!tO%ci3d2y!t4%di3e2y!t3%ei3f2y!t2%fi3g3x2!sK%gi3h3x2!sL%hi3i3x2!sM%ii3j3x2!tY%ji3k3x2!tY%ki3l3x2!tY%li3m3x2!tY%mi3n3x2!v8%ni3o3x1!tg%oi3p3x!v'&pi3q2!%Xp$3qi3r2!%Y2$3ri3s2!%Yv$3si3t2!%Z8$3ti3u2!%yU$3ui3v5check!s5$vi3w4dmax!s4$wi3x5flags!s5$xi3y8havedict!s8$yi3z4wrap!s4$zi3{4las!sB%{i3|4mod!zq$3|i3}2zf!s2$}i3~2za!s2$~i401!yh$40i415wnex!sf$41i425whav!sg$42i435wsiz!s5%3i445wbit!ti$44i454jun!u<$45i462b!s@%6i473dcb!s3$7i482d!t|$48i491m!s1$9i4:1Q!s1$:o").
Qed.
End IsdRunP.
