(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/InfcClPinvU.v (md5 c6ff9623), by rename (                  --pname --mod FlGen6u=J6P.FlGen6p --mod FlInf6u=J6P.FlInf6p --mod IS6=DP.Zi.IS6P --mod ISLayout=J6S.ISLayout --mod IfShape=J6S.IfShape --mod IfSpec=J6S.IfSpec --mod InfcClPinvU=J6P.InfcClPinvP --mod InfcFfOk=J6S.InfcFfOk --mod InfcLlU=J6P.InfcLlP --mod InffastClPinvU=J6P.InffastClPinvP --mod InffastCtx=J6S.InffastCtx --mod InffastFastOk=J6S.InffastFastOk --mod InffastFfOk=J6S.InffastFfOk --mod InffastFrame=J6S.InffastFrame --mod InffastGfastOb=J6S.InffastGfastOb --mod InffastModel=J6S.InffastModel --mod InffastSafe=J6S.InffastSafe --mod InflCallC=J6U.InflCallC --mod InflDict6m=J6U.InflDict6m --mod InflInvC=J6U.InflInvC --mod InflMem=J6S.InflMem --mod InflWb0=J6U.InflWb0). NEW. *)
(*         (E9p, 2026-10-28): J6U/InffastClPinvU.cl_pinv over InflateInvC.pinvc, in the words of       's
   J6U/InflA_Cl3.cl_pinv_stmt (CLPINVc). The proof is the plain one; bcnt is carried (the bits do not change). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb ItCovIface ItCovRep InftreesCoverage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec InfcKit InflateInvCov InfcArms1 InfcArms3 InfcArms4 InfcArms5 InfcArms6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvTbl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6ip InflA_ClSp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Theorem cl_pinvc : forall (NI NO WN TOT0 : Z) s c r,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = CODELENS -> is_nlen s + is_ndist s <= is_have s -> ir_ret r = 0 ->
  arr_get (is_lens s) 256 <> 0 -> it_ret (cd_call1 s) = 0 -> it_ret (cd_call2 (cd_S1 s (cd_call1 s))) = 0 ->
  pinvc NI NO WN TOT0 (mkW (iset_mode (cd_S2 (cd_S1 s (cd_call1 s)) (cd_call2 (cd_S1 s (cd_call1 s)))) LEN_) c (irset_ret r 0)).
  Proof.
    intros NI NO WN TOT0 s c r PI Hm HV R0 E256 R1 R2.
    pose proof PI as ([NI32 NO32] & _).
    remember (cd_call1 s) as q1 eqn:EQ1. destruct q1 as [[[[ret1 tbl1] next1] lb1] work1]. cbn [it_ret fst snd] in R1. subst ret1.
    remember (cd_call2 (cd_S1 s (0, tbl1, next1, lb1, work1))) as q2 eqn:EQ2. destruct q2 as [[[[ret2 tbl2] next2] db2] work2]. cbn [it_ret fst snd] in R2. subst ret2.
    unfold cd_call1 in EQ1. unfold cd_call2, cd_S1 in EQ2. unfold cd_S2, cd_S1.
    cbn [it_tbl it_table it_bits it_work fst snd iset_work iset_lenbits iset_next iset_lencode iset_codes iset_distbits iset_distcode is_lens is_nlen is_ndist is_codes is_next is_work] in EQ2 |- *.
    pose (w := mkW s c r). change (mkW s c r) with w in PI. change s with (w_s w) in Hm, HV, E256, EQ1, EQ2 |- *. change c with (w_c w). change r with (w_r w) in R0 |- *.
    clearbody w. clear s c r.
    dworld w. cbn [w_s w_c w_r is_mode is_nlen is_ndist is_have is_lens ir_ret is_codes is_work is_next] in Hm, HV, E256, R0, EQ1, EQ2 |- *. pinv_open PI.
    subst f_mode. sinv_triage. destruct Qcodelens as (QN & QD & QH & QCT & QL15).
    wred. wred in EQ2.
    (* [comment removed for export] *)
    pose proof (inflate_table_lengths LENS f_lens 0 f_nlen f_codes 0 9 f_work) as LEN1. cbv zeta in LEN1. rewrite <- EQ1 in LEN1. cbn [fst snd] in LEN1.
    pose proof (tab_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(clear - QN; lia)
                  ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; clear - Hs HV QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; clear; lia) ltac:(rewrite Awork; clear - QN; lia)) as TS1.
    rewrite <- EQ1 in TS1. cbn [fst snd] in TS1.
    pose proof (ARRB_table LENS f_lens 0 f_nlen f_codes 0 9 f_work Sarrb Acodes Awork) as AR1. rewrite <- EQ1 in AR1. cbn [fst snd] in AR1.
    pose proof (rep_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work ltac:(clear - QN; lia)
                  ltac:(intros s Hs; rewrite Z.add_0_l; apply QL15; clear - Hs HV QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(clear; lia) ltac:(clear; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; clear; lia) ltac:(rewrite Awork; clear - QN; lia)) as RS1.
    rewrite <- EQ1 in RS1. cbn [fst snd] in RS1. specialize (RS1 eq_refl).
    destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _).
    destruct (TS1 eq_refl) as (TL1 & BL1 & NX1 & _ & OUT1). cbn [it_room] in NX1. unfold ENOUGH_LENS in NX1.
    (* [comment removed for export] *)
    pose proof (inflate_table_lengths DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as LEN2. cbv zeta in LEN2. rewrite <- EQ2 in LEN2. cbn [fst snd] in LEN2.
    pose proof (tab_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(clear - QD; lia)
                  ltac:(intros s Hs; apply QL15; clear - Hs HV QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros _; clear - QD; lia) ltac:(clear; lia) ltac:(clear - NX1 BL1; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; clear - NX1 BL1; lia) ltac:(rewrite LW1, Awork; clear - QD; lia)) as TS2.
    rewrite <- EQ2 in TS2. cbn [fst snd] in TS2.
    pose proof (ARRB_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 AR1 ltac:(rewrite LT1; exact Acodes) ltac:(rewrite LW1; exact Awork)) as AR2.
    rewrite <- EQ2 in AR2. cbn [fst snd] in AR2.
    pose proof (rep_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1 ltac:(clear - QD; lia)
                  ltac:(intros s Hs; apply QL15; clear - Hs HV QD QN; lia)
                  ltac:(intros X; discriminate X) ltac:(intros _; clear - QD; lia) ltac:(clear; lia) ltac:(clear - NX1 BL1; lia)
                  ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; clear - NX1 BL1; lia) ltac:(rewrite LW1, Awork; clear - QD; lia)) as RS2.
    rewrite <- EQ2 in RS2. cbn [fst snd] in RS2. specialize (RS2 eq_refl).
    destruct LEN2 as [LT2 LW2]. destruct AR2 as (AR2 & _ & _ & _).
    destruct (TS2 eq_refl) as (TD2 & BD2 & NX2 & _ & OUT2). cbn [it_room] in NX2. unfold ENOUGH_DISTS in NX2.
    assert (TL2 : tab_ok LENS (cat tbl2 (CDyn 0)) lb1 next1 = true).
    { apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace next1 with (next1 - 0) by lia. exact TL1. }
      intros i Hi. cbn [cat]. Transparent cat. unfold cat. apply OUT2. lia. }
    assert (TOK : tables_okf (CDyn 0) (CDyn next1) lb1 db2 next2 tbl2 = true).
    { apply tables_okf_dyn_intro; [clear - NX1 NX2 BL1 BD2; lia | clear - NX1 NX2 BL1 BD2; lia | exact TL2 | exact TD2]. }
    assert (RL2 : rep_ok (cat tbl2 (CDyn 0)) lb1).
    { apply (rep_ok_ext LENS (cat tbl1 (CDyn 0)) _ lb1 (next1 - 0) TL1); [| exact RS1].
      intros i Hi. unfold cat. apply OUT2. lia. }
    assert (TREP : rep_ok (cat tbl2 (CDyn 0)) lb1 /\ rep_ok (cat tbl2 (CDyn next1)) db2) by (split; [exact RL2 | exact RS2]).
    pinv_auto. all: intros; first [exact TOK | exact TREP].
  Qed.
End FXG.
