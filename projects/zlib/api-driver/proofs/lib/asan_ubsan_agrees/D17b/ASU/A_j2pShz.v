From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pShz () := KReplay.lz_vm "##B~K47Corelib4Init5Logic3and01C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr27ShadowA3shzC:!syd6DAUImg5psegs!u4,7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3I!vi<0!vir4shz0!vjm:PAEF_BLOCK!s{m8!s{$EXT!sym<!sy'_MAX!vqj5RTlsA8RERRNO_A!{u82ex01I!z%?!xOs;shz_last_okC9!t%Z3Lib3Arr4u8ro!tor9s!s-$_of!t#uz_bytes!wQ9or02!|w82eq00!~n@1C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<6modulo!sF<3sub!sC=add!u@29Datatypes:comparison!uL/!sL>1!sLH3C!vZ76eq_ind!vv84True00!sB85False!to4!s_/1!t?89!s_$_ind!u+H2!}M:q!#:Cb3ASU8A_j2pShz2JZ6j_u8ro!w]<4bool!wW>!sF%1!#5I`!tc/d<lit!{v%_ok!s~e=MainFactsAsan>!sO$mem_facts!{N=of_natC!um;6lengthI45stdpp9bitvector;definitions2bv!}W@N02!|:=pow!tL,5Lists7ListDef6repeatC!tK@7Z_to_bv!#<wrnshz!szj:SpineStmtA9glob_shzS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition mwr_covers (A k : Z) (f : mfact) : bool :=
  match f with MWr (ZLit b) n => (b <=? A) && (A + k <=? b + n) | _ => false end.

Lemma mwr_cover : forall segs V m fs A k, Forall (mfact_ok segs V m) fs -> existsb (mwr_covers A k) fs = true ->
  0 <= k -> wr_at segs m A k.
Proof.
  intros segs V m fs A k HF HE Hk. apply existsb_exists in HE as (f & Hin & Hf).
  destruct f as [b w v|b n|b w v|b n|b n c|lo hi|b n|b n|b n]; cbn in Hf; try discriminate.
  destruct b as [b| | | | |]; try discriminate.
  apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (proj1 (Forall_forall _ _) HF _ Hin) as W. cbn [mfact_ok zv] in W. destruct W as (W1 & W2 & W3).
  split; [lia|]. split; [lia|]. intros i Hi. specialize (W3 (A - b + i) ltac:(lia)).
  replace (b + (A - b + i)) with (A + i) in W3 by lia. exact W3.
Qed.

Definition lit_at (a : Z) : Z := match lit_find asan_mem_facts a with Some z => z | None => 0 end.

Section JZ.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_u8ro : forall A bs, lit_bytes_ok asan_mem_facts A bs = true -> 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
    u8ro asegs m A bs.
  Proof using J.
    intros A bs H H0 H1. destruct (j_lit_cells en inp w V m mo J A bs H H0 H1) as [[_ B] _].
    unfold u8ro. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  Qed.

  Lemma j_wr : forall A k, existsb (mwr_covers A k) asan_mem_facts = true -> 0 <= k -> wr_at asegs m A k.
  Proof using J. intros A k H. exact (mwr_cover asegs V m _ A k (j_mfc en inp w V m mo J) H). Qed.

  Ltac jshz0 := unfold shz0; apply j_u8ro; [vm_compute; reflexivity | vm_compute; intro; discriminate
                                          | vm_compute; intro; discriminate].
  Ltac jshz :=
    lazymatch goal with |- shz _ _ ?P ?len =>
      let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
      exists r; split; [unfold shz_last_ok; first [left; reflexivity
                                                  | right; split; [split; vm_compute; intro; discriminate
                                                                  | vm_compute; reflexivity]]
                       | apply j_u8ro; [vm_compute; reflexivity
                                                              | vm_compute; intro; discriminate
                                                              | vm_compute; intro; discriminate]]
    end.
  Ltac jshw := unfold shw; apply j_wr; [vm_compute; reflexivity | vm_compute; intro; discriminate].

  Lemma j_amp_gshS : SpineStmtA.glob_shzS m.
  Proof using J.
    ltac2:(KReplay.run1z (kr_t_A_j2pShz ()) [] "##S0p%1p%2p'2g0000S10g000KS11g001^S12p,1mg002nS13g003LS14Q!s%1g0041S15Q!s%&!s@+5!s+'5!sX2Q15g004VS16O1O1S17!s,%8O1S19O1!s$ES1:Q13Q!sf$4g005;S1;Q11Q!u$%!sB$!tA3Q!tq95!tw-!tJ2S1<!tM;=!tM,S1>Q1;g005VS1?!tP>!t\2!t&$S1@O1S1A!t05B!si$9O1S1CO4S1DQ1;Q!t-@!u@%!sq6E!sT1!w;&FO1S1GO1S1HO4S1I!t-D!t4+!u%$JO1S1K!t93LQ!st%M!t|G!sd4N!sd&O!tZG5Q1JO!ub4P!si&Q!si0g006jS1R!sq$!y}$SO4S1T!sK38?S1Ug009RS1VO4S1W!sH3:iS1X!sm$!v^$YO4S1Z!vYM!|4>7!uC3!s$7S1[!t-1!|s/!xG&\!sW1]O4S1^!wSD!tq/!s;85!vX$!s$GS1_!u{=G!sJ'`!sW/aO4S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2S1kO2g00<?S1lg00<YS1mQ1m!}@%=7S1nQ!#3&+f0O3g00>RS1o!x9,?XS1pQ1:O1S1qg00A1S1r!s\2O4O2i201rpB0120!sA'Q10Q!t00!s-'O3S1sQ!t4+Q1qQ!sz0!sN/tO4g00BJS1ug00BdS1vQ!we&6O1g00C>S1wO3S1x!yw$;g00C\S1y!ss42S1zQ!s>2\!s>%{O2S1|g00D8S1}g00DTS1~g00E4S20g00EQS21!tp-O2!s0/H!s5/S22O2!uq$|Q2!s/%zQ1{Q1vg00EnS23g00FTS24g00G:S25!w=$G`S26Q23Q24!s+$3p-0f0g00H<S27g00HXS28Q28i211cn0112100030!s#$i221e!wD$2g00I5S29Q25f0O6Q28g00IQQ28f0O2S2:i231HpB2123i241x!s]$4Q1zdQ1vQ!tm$J0S2;Q25O3Q!tc&;!tc-Q28Q27Q28!tT3!tO%Q!tJ/Q2:!t9%!t4%S2<Q1{dO4S2=g00JVS2>!t-%O2S2?Q22dO4O3Q1seg00K0S2@!y4$tQ2>g00LES2Ag00LeS2BO2S2C!u%$Ag00MES2Dg00N]S2E!sZ%O3Q2BO3dQ2<!xf$wQ1qO2!s5'21Q!{7$P<S2Fg00P\S2Gg00Q<g00Q_!}:$S2HO1S2IQ1tO2O1!|[$R=!}m'6O1!y]&`!xg%JO2dO5O4O4!xe$>Q1kQ1lQ!}&'!{s$=!|G/!{j/pQ1=O1S2K!{r$!sM0O4O2!|i9=!|A62L!s}-!su3!sN/MO4Q1uQ!|G&|Q1}Q1~Q20!v9$=!{QHN!{Q,NQ2=Q2?Q2N!x1%2LeQ2@Q2KQ2MQ!wo'Q2DQ2E!s;%!we52K!we02KQ2FQ2GQ2IQ2M!wG%Q!w'3DQ1jQ2@!v^$BO1S2Og00RZS2PQ2Ig00S9Q2HQ1wO2S2Qg00S_S2RQ1BQ1CO2O3S2S!tk4OQ2S!tk6O!tk1O!tk-S!tk1Q1De!tk$IQ1i!tk'EO1S2TQ!tf$Q2QQ2RQ1E!vo$O3S2U!tT4TQ2U!tT6T!tT1T!tT-U!tT3I!tT%MQ1h!tT'LO1S2V!tT1L!tT+W!tT4VQ2W!tT6V!tT1V!tT-W!tT3M!tT%OQ1g!tT'NO1S2X!tT1N!tT+Y!tT4XQ2Y!tT6X!tT1X!tT-Y!tT3O!tT%QQ1f!tT'PO1S2Z!tT1P!tT+[!tT4ZQ2[!tT6Z!tT1Z!tT-[!tT3Q!tT%TQ1e!tT'RO1!tQ1RQ1S!tQ%\!tQ3!sV+\!#525!sB%!#570!sV'!t`+\!t`3T!t`%WQ1d!t`'U!t`3UQ1V!t`%]!t`7!sV$]!t`9U!t`6U!t`0]!t`3W!t`%ZQ1c!t`'X!t`3XQ1Y!t`%^!t`7!sV$^!t`9X!t`6X!t`0^!t`3Z!t`%^Q1b!t`'[O1S2_!tc1[Q1]!tc%`!yR4_Q2`!yR6_!yR1_!tT-`!tT3^!yI+_O1S2a!tK1_Q1a!tK%b!tK4aQ2b!tK6a!tK1a!tK-b!tK3beO4!s$7g00U3p,1mO1eo").
Qed.

  Lemma j_amp_dslw : shw psegs m ArmStmtA.A_DSLC_LO (ArmStmtA.A_DSLC_HI - ArmStmtA.A_DSLC_LO).
  Proof using J. jshw. Qed.

  Lemma j_stage_shz : shz psegs m A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN.
  Proof using J.

    unfold shz. exists 0. split; [left; reflexivity|].
    unfold u8ro, shz_bytes.
    assert (Hn : Z.of_nat (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN))
                 = ltac:(let r := eval vm_compute in
                           (Z.of_nat (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN))) in
                         exact r))
      by (vm_compute; reflexivity).
    assert (Ha : shadow_of A_mainStmt.A_READ_STAGE
                 = ltac:(let r := eval vm_compute in (shadow_of A_mainStmt.A_READ_STAGE) in exact r))
      by (vm_compute; reflexivity).
    revert Hn.
    generalize (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN)) as n. intros n Hn.
    pose proof (j_find en inp w V m mo J
      ltac:(let r := eval vm_compute in
              (match List.find (fun f => match f with
                                         | MZeroC (ZLit b) l =>
                                             (b <=? shadow_of A_mainStmt.A_READ_STAGE)
                                             && (shadow_of A_mainStmt.A_READ_STAGE
                                                 + Z.of_nat (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN)
                                                 <=? b + l)
                                         | _ => false end) asan_mem_facts with
               | Some f => f | None => MImg 0 0 end) in exact r)
      ltac:(vm_compute; reflexivity)) as HF.
    lazymatch type of HF with
    | mfact_ok _ _ _ (MZeroC (ZLit ?a) ?l) =>
        set (a0 := a) in HF; set (l0 := l) in HF;
        assert (Ea : a0 = a) by reflexivity; assert (El : l0 = l) by reflexivity;
        clearbody a0 l0
    end.
    cbn [mfact_ok zv] in HF. destruct HF as [[_ B] _].
    cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. unfold zeros in B.
    pose proof (Z2Nat.id l0 ltac:(lia)) as HK. revert B HK.
    generalize (Z.to_nat l0) as k. intros k B HK.
    destruct B as (_ & B2 & B). rewrite repeat_length in B2.
    assert (L : length (repeat (Z_to_bv 8 0) n ++ [Z_to_bv 8 0]) = S n)
      by (rewrite length_app, repeat_length; cbn [length]; lia).
    split; [lia|]. split; [rewrite L; lia|].
    intros i Hi. rewrite L in Hi.
    rewrite <- repeat_cons. change (Z_to_bv 8 0 :: repeat (Z_to_bv 8 0) n) with (repeat (Z_to_bv 8 0) (S n)).
    rewrite nth_error_repeat by lia.
    specialize (B (Z.to_nat (shadow_of A_mainStmt.A_READ_STAGE - a0 + Z.of_nat i))). rewrite repeat_length in B.
    rewrite Z2Nat.id in B by lia. rewrite nth_error_repeat in B by lia.
    replace (shadow_of A_mainStmt.A_READ_STAGE + Z.of_nat i)
      with (a0 + (shadow_of A_mainStmt.A_READ_STAGE - a0 + Z.of_nat i)) by lia.
    apply B. lia.
  Qed.

  Lemma j_stage_win : Callee6a.asan_win m A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN.
  Proof using J.
    unfold Callee6a.asan_win, A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN.
    split; [unfold amem_rng, SHB; left; vm_compute; split; intro; discriminate|].
    split; [vm_compute; intro; discriminate|].
    let lo := eval vm_compute in (64 * (AddrAU.d_read_stage / 64)) in
    let hi := eval vm_compute in (64 * ((AddrAU.d_read_stage + AddrAU.dz_read_stage + 63) / 64)) in
    exists lo, hi.
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; intro; discriminate|].
    split; [vm_compute; intro; discriminate|]. jshw.
  Qed.

  Lemma j_amp_cli : StderrW0A.cli_strs_okA m.
  Proof using J.
    unfold StderrW0A.cli_strs_okA, StderrW0A.CLI_STRS_A. split.
    - repeat (apply Forall_cons; [cbn [fst snd]; jshz0|]). apply Forall_nil.
    - jshw.
  Qed.
End JZ.
