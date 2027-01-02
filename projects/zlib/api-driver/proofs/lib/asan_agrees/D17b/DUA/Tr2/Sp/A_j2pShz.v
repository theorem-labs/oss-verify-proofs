(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                        md5               *)
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            
                                                                                                                                                                                                                                                                                                      
(*            (J2-P,           ): the image globals' shadow at main's entry. The start-up registers the globals and
   poisons their redzones; the facts give every shadow byte of the image (MZeroC / MZero / MFill) and its writability
   (MWr). amain_preA's glob_shzS, the statics' writable shadow (amp_dslw) and read_stage's shadow (amp_stage) follow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA LayoutA RTlsA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pShd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pShz () := KReplay.lz_vm "##AsK47Corelib4Init5Logic3and01C;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr27ShadowA3shzC:!sr]5DAImg5psegs!t},7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3I!vZ<0!vZk4shz0!v[e:PAEF_BLOCK!sse8!ss$EXT!sqe<!sq'_MAX!vRc5RTlsA8RERRNO_A!{@82ex01I!y[?!x%l;shz_last_okC9!szT3Lib3Arr4u8ro!tbk9s!s-$_of!sxnz_bytes!w69or02!|682eq00!~,@1C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<6modulo!sF<3sub!sC=add!u@29Datatypes:comparison!uL/!sL>1!sLH3C!vZ76eq_ind!vv84True00!sB85False!to4!s_/1!t?89!s_$_ind!u+H2!}2:q01C=!z6a2Sp8A_j2pShz2JZ6j_u8ro!w^<4bool!wX>!sF%1C<!tdld<lit!{x%_ok!#5yZ2AS=MainFactsAsan>!sH$mem_facts!{I=of_natC!ug;6lengthI45stdpp9bitvector;definitions2bv!}R@N02!|5=pow!tL,5Lists7ListDef6repeatC!tK@7Z_to_bv!#<1knshz!ssc:SpineStmtA9glob_shzS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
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

(** the byte value the facts give at a (0 if none) *)
Definition lit_at (a : Z) : Z := match lit_find asan_mem_facts a with Some z => z | None => 0 end.

Section JZ.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_u8ro : forall A bs, lit_bytes_ok asan_mem_facts A bs = true -> 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
    u8ro asegs m A bs.
  Proof.
    intros A bs H H0 H1. destruct (j_lit_cells en inp w V m mo J A bs H H0 H1) as [[_ B] _].
    unfold u8ro. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  Qed.

  Lemma j_wr : forall A k, existsb (mwr_covers A k) asan_mem_facts = true -> 0 <= k -> wr_at asegs m A k.
  Proof. intros A k H. exact (mwr_cover asegs V m _ A k (j_mfc en inp w V m mo J) H). Qed.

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
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_j2pShz ()) [] "##S'p%1p%2p'2g0000S10g000KS11g001WS12p,1mg002_S13g003=S14Q!s%:g003bS15!s4$5!s='5!s2-!s%+5g004GS16O1O1S17!s,%8O1S19O1!s$ES1:Q13Q!sf$4g004lS1;Q11Q!u$%!sB$!tA3!s245!tn15Q!tJ5S1<O1S1=O1S1>!sC5?!tS,S1@Q1;g005GS1A!tV>!t8%!ss6B!sT$9O1S1CO4S1DQ1;Q!sq@!u-+!tn$E!sy5F!s\1!w4&GO1S1HO1S1IO4S1J!t6D!t3%EO1S1K!t13LQ!sl%M!t|G!sd4N!sd&O!tRG!sm+<!sm1!ss'P!ss&Q!ss0g006TS1R!s{$!yx$SO4S1T!sK37aS1Ug008lS1VO4S1W!sH3:;S1X!sm$!v`$YO4S1Z!umG!s%;!sG+7!uG7!s$3S1[!t-1!z~/!xI&\!sW1]O4S1^!tnG!s/2!u458O1!s$GS1_!x+=H!sJ'`!sW/aO4S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2S1kO2g00;JS1lg00;dS1mQ1m!}5%<BS1nQ!~},f0O3g00=VS1o!x9,>VS1pQ1:O1S1qg00?hS1r!s\2O4O2i201rpB0120!sA'Q10Q!t00!s-'O3S1sQ!t4+Q1qQ!sz0!sN/tO4g00A:S1ug00ATS1vQ!we&6O1g00AnS1wO3S1x!yw$;g00BLS1y!ss42S1zQ!s>2\!s>%{O2S1|g00BhS1}g00CDS1~g00CdS20g00DAS21!tp-O2!s0/I!s5/S22O2!uq$|Q2!s/%zQ1{Q1vg00D^S23g00EDS24g00EjS25!w=$FPS26Q23Q24!s+$3p-0f0g00FlS27g00GHS28Q28i211cn0112100030!s#$i221e!wD$2g00GeS29Q25f0O6Q28g00HAQ28f0O2S2:i231HpB2123i241x!s]$4Q1zdQ1vQ!tm$H`S2;Q25O3Q!tc&;!tc-Q28Q27Q28!tT3!tO%Q!tJ/Q2:!t9%!t4%S2<Q1{dO4S2=g00IFS2>!t-%O2S2?Q22dO4O3Q1seg00I`S2@!y4$tQ2>g00K6S2Ag00KVS2BO2S2C!u%$Ag00L6S2Dg00MOS2E!sZ%O3Q2BO3dQ2<!xf$wQ1qO2!s5'21Q!{7$NgS2Fg00OGS2Gg00Ogg00PJ!}:$S2!s'$IQ1tO2O1!|[$Ph!}m'6O1!y]&`!xg%JO2dO5O4O4!xe$@Q1kQ1lQ!}&'!{s$?!|G/!{j/pQ1?O1S2K!{r$!sM0O4O2!|i9?!|A62L!s}-!su3!sN/MO4Q1uQ!|G&|Q1}Q1~Q20!v9$?!{QHN!{Q,NQ2=Q2?Q2N!x1%2LeQ2@Q2KQ2MQ!wo'Q2DQ2E!s;%!we52K!we02KQ2FQ2GQ2IQ2M!wG%Q!w'3DQ1jQ2@!v^$BO1S2Og00QES2PQ2Ig00QdQ2HQ1wO2S2Qg00RJS2RQ1BQ1CO2O3S2S!tk4OQ2S!tk6O!tk1O!tk-S!tk1Q1De!tk$JQ1i!tk'FO1S2TQ!tf$Q2QQ2RQ1F!vo$O3S2U!tT4TQ2U!tT6T!tT1T!tT-U!tT3J!tT%MQ1h!tT'LO1S2V!tT1L!tT+W!tT4VQ2W!tT6V!tT1V!tT-W!tT3M!tT%OQ1g!tT'NO1S2X!tT1N!tT+Y!tT4XQ2Y!tT6X!tT1X!tT-Y!tT3O!tT%QQ1f!tT'PO1S2Z!tT1P!tT+[!tT4ZQ2[!tT6Z!tT1Z!tT-[!tT3Q!tT%TQ1e!tT'RO1!tQ1RQ1S!tQ%\!tQ3!sV+\!#525!sB%!#570!sV'!t`+\!t`3T!t`%WQ1d!t`'U!t`3UQ1V!t`%]!t`7!sV$]!t`9U!t`6U!t`0]!t`3W!t`%ZQ1c!t`'X!t`3XQ1Y!t`%^!t`7!sV$^!t`9X!t`6X!t`0^!t`3Z!t`%^Q1b!t`'[O1S2_!tc1[Q1]!tc%`!yR4_Q2`!yR6_!yR1_!tT-`!tT3^!yI+_O1S2a!tK1_Q1a!tK%b!tK4aQ2b!tK6a!tK1a!tK-b!tK3beO4!s$7g00SWp,1mO1eo").
Qed.

  Lemma j_amp_dslw : shw psegs m ArmStmtA.A_DSLC_LO (ArmStmtA.A_DSLC_HI - ArmStmtA.A_DSLC_LO).
  Proof. jshw. Qed.

  Lemma j_stage_shz : shz psegs m A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN.
  Proof.
    (* the stage's shadow lies inside ONE zero range of the start-up's facts (an MZeroC fact). That fact is FOUND by
       computation (the first MZeroC fact of asan_mem_facts that covers the stage's whole shadow) and taken once (j_find);
       its range statement covers the whole list, in place of [jshz]'s per-byte look-ups. The zero list is never
       unfolded: its length stays behind the variable k. No address is written: every value is computed. *)
    unfold shz. exists 0. split; [left; reflexivity|].
    unfold u8ro, shz_bytes.
    let nn := eval vm_compute in (Z.of_nat (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN))) in
    let a := eval vm_compute in (shadow_of A_mainStmt.A_READ_STAGE) in
    let f := eval vm_compute in
      (List.find (fun g => match g with
                           | MZeroC (ZLit b) k => (b <=? a) && (a + nn + 1 <=? b + k)
                           | _ => false end) asan_mem_facts) in
    lazymatch f with
    | Some (MZeroC (ZLit ?b) ?kz) =>
      assert (Hn : Z.of_nat (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN)) = nn)
        by (vm_compute; reflexivity);
      assert (Ha : shadow_of A_mainStmt.A_READ_STAGE = a) by (vm_compute; reflexivity);
      rewrite Ha; clear Ha; revert Hn;
      generalize (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN)) as n; intros n Hn;
      pose proof (j_find en inp w V m mo J (MZeroC (ZLit b) kz) ltac:(vm_compute; reflexivity)) as HF;
      cbn [mfact_ok zv] in HF; destruct HF as [[_ B] _];
      cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B; unfold zeros in B;
      pose proof (Z2Nat.id kz ltac:(lia)) as HK; revert B HK;
      generalize (Z.to_nat kz) as k; intros k B HK;
      destruct B as (_ & B2 & B); rewrite repeat_length in B2;
      assert (L : length (repeat (Z_to_bv 8 0) n ++ [Z_to_bv 8 0]) = S n)
        by (rewrite length_app, repeat_length; cbn [length]; lia);
      split; [lia|]; split; [rewrite L; lia|];
      intros i Hi; rewrite L in Hi;
      rewrite <- repeat_cons; change (Z_to_bv 8 0 :: repeat (Z_to_bv 8 0) n) with (repeat (Z_to_bv 8 0) (S n));
      rewrite nth_error_repeat by lia;
      specialize (B (Z.to_nat ((a - b) + Z.of_nat i))); rewrite repeat_length in B;
      rewrite Z2Nat.id in B by lia; rewrite nth_error_repeat in B by lia;
      replace (a + Z.of_nat i) with (b + ((a - b) + Z.of_nat i)) by lia;
      apply B; lia
    end.
  Qed.

  Lemma j_stage_win : Callee6a.asan_win m A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN.
  Proof.
    unfold Callee6a.asan_win, A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN.
    split; [unfold amem_rng, SHB; left; vm_compute; split; intro; discriminate|].
    split; [vm_compute; intro; discriminate|].
    let lo := eval vm_compute in (64 * (AddrA.d_read_stage / 64)) in
    let hi := eval vm_compute in (64 * ((AddrA.d_read_stage + AddrA.dz_read_stage + 63) / 64)) in
    exists lo, hi.
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; intro; discriminate|].
    split; [vm_compute; intro; discriminate|]. jshw.
  Qed.

  (**         B7 gap 3 (a), proposed: main's seven .rodata literals' shadow is zero (none meets a registered global's
      redzone) and the R segment's shadow writable *)
  Lemma j_amp_cli : StderrW0A.cli_strs_okA m.
  Proof.
    unfold StderrW0A.cli_strs_okA, StderrW0A.CLI_STRS_A. split.
    - repeat (apply Forall_cons; [cbn [fst snd]; jshz0|]). apply Forall_nil.
    - jshw.
  Qed.
End JZ.
