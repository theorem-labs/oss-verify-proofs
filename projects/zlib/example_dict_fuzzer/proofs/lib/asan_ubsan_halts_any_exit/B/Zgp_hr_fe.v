(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay RefDeflFast6 RefDeflSafeFB DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zgp_hr_fe () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3sndc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe8htrip_feC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z;DeflateSafe7hf_bodyC47Corelib4Init9Datatypes3fstc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe8hloop_feI47Corelib4Init5Logic3and00K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk8loop_out00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlkAdeflate_huff_loopK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe9htail_fe1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlkAdeflate_huff_bodyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z;DeflateSafe:hf_body_eqK47Corelib4Init9Datatypes3nat02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe8htail_feI47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe6hbs_okK47Corelib7Numbers7BinNums8positive03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe8rtrip_feC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z;DeflateSafe7rl_bodyc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe8rloop_feC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk@deflate_rle_loopc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe9rtail_fe1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk@deflate_rle_bodyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z;DeflateSafe:rl_body_eqc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe8rtail_fec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zgp_hr_fe6rbs_ok".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition htally_fe (s1 : deflate_state) : Prop :=
  snd (hf_tally s1) = true -> fb_entry (fst (hf_tally s1)) 0.

Definition htrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (hf_fill s flush) = None -> htally_fe (fst (hf_fill s flush)).

Fixpoint hloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => htrip_fe s flush
           /\ match snd (hf_body s flush) with
              | LCont => hloop_fe f (fst (hf_body s flush)) flush
              | _ => True
              end
  end.

Lemma hloop_fe_S : forall f s flush,
  hloop_fe (S f) s flush = (htrip_fe s flush /\ match snd (hf_body s flush) with LCont => hloop_fe f (fst (hf_body s flush)) flush | _ => True end).
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_hr_fe ()) [] "p'0h01fh15flushh21si002bsi011xp;2p;3p10000p4p70R0p1001Gp4p710p8P0g001eR0p4p710p8g002Bj26Tg003aj25TP0j30Tg005Aj31Tg005^j34Tg007=j22Tg007Xj23Tg0082g008QR0g00::p-0R1f1R2f0R3'6g00:XR4P11523R29004f2A1042;43g00<:R3P3n011010003000010100'2'3W1W2W0o"). Qed.

Definition htail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Definition htail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => htail_fe1 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_fe_S : forall flush f X,
  htail_fe flush (S f) X = match snd (hf_body X flush) with
                           | LCont => htail_fe flush f (fst (hf_body X flush))
                           | LBreak => htail_fe1 (fst (hf_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_hr_fe ()) [] "p'0h01pi001ph11Xh22bsi012bsh31fh45flushh51oi021oh62s'i031bi041di051li061si071xp;2p;1p;3p;4p;6g00<VR0j29Tg003aj2=Tg00=6R1j1>Tg00=Xj32Tg00?Aj1ETg00?cj45Tg00@Cj2?Tg00@ej23Tg007Xj28Tg00BEj2DTg00Cnj2CTg001Gj6ATg00EQj1@Tg00F0j3:Tg001ej3;Tg005Aj3<Tg00GOj3BTg008QR2f1R3f0R43;p=0f2R5=<23/34p=1g00:XR6=;24p=7A<264p=6p-0R7?B34p=4g00::g00821926R81=45R9P1g00GiR:P7%>:R;P0P2P6192;R<P4P6P<P4f4R=f5R>723P2P;P3%E:R?C5R@P2P;P51?:4RAC5RBn011020003000010101n2001107000120106102RC'0g00<:RDf3RE91;Cn10110700021010300P6P71=3ERC#7P1P:P7%6CRC=25ERF,0;PDA1;FEn1011070002101030013CEPDn011070003000010101'4X08P9P8P0P2P6P1P:P7P0P2P6P<P4P6P<P4f6R092>3P@PBn011020003000010101n2001107000120106102R>,0;PDA1;>=n10110700021010300P6P7%74P1P:P7%64R>=2E=R8,0;PDA1;8=n1011070002101030013>=PDn011070003000010101'4P4P6P1P:P7P6P<P4f7R>f8R=725R8P2P;P5P?C5P2P;PEPAC5n011020003000010101RA,0;PDA1;A=n10110700021010300P6P7P4P1P:P710;8PDA1;8=n10110700021010300135=PDn011070003000010101'4P4P1P:P7A203>R=,0;PDA1;=>n10110700021010300,87133>,87187DX2:P4O1n011050003000010101P1P:P7P6P<P4P=P@PBn011020003000010101RB,0;PDA1;B>n10110700021010300P6P7P2P6P3P4C5RB#7P1P:P7%6BRB=20>R0,0;PDA1;0>n1011070002101030013B>PDn011070003000010101'4eX56X62P3P4O2n2001100000121104105b01D451C45EAP1P:P7%@3RB?245R>,0;PDA1;>5n10110700021010300P6P7%79R>P1P:P7%69R9=235R:,0;PDA1;:5n101107000210103001395R:PDn011070003000010101'4eA:5B4P6P7P>A:539P:PDn011070003000010101'4eX12W3W4o"). Qed.

Definition huff_fe (d : deflate_state) (flush : Z) : Prop := hloop_fe (lz_fuel d) d flush /\ htail_fe flush (lz_fuel d) d.

Fixpoint hbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (hf_body s flush) with
              | LCont => hbs_ok f (fst (hf_body s flush)) flush
              | _ => True
              end
  end.

Lemma hbs_ok_S : forall f s flush,
  hbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (hf_body s flush) with LCont => hbs_ok f (fst (hf_body s flush)) flush | _ => True end).
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_hr_fe ()) [] "p'0h01fh15flushh21si002bsi011xp;1p;2p;3g00IMj13Tg00J2j11Tg00JPj10Tg00K5j24Tg00KRj1=Tg00Koj1;Tg00MWj2:Tg00N3j25Tg007=j22Tg003aj26Tg001ej37Tg005Aj38Tg00NOj39Tg007Xj2<Tg0082g008QR0g00::p-0R1g00OlR2#3#1%02#0#0#0#3#1'4R2#=f1R3#;R4':1542'2g00:XR4P1f0R1,63R39704f2A8043;91g00<:R1P1n011010003000010100'2'<W1W2W0o"). Qed.

Definition rtally_fe (s2 : deflate_state) : Prop :=
  snd (rl_tally s2) = true -> fb_entry (fst (rl_tally s2)) 0.

Definition rtrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (rl_fill s flush) = None -> rtally_fe (rl_run (fst (rl_fill s flush))).

Fixpoint rloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => rtrip_fe s flush
           /\ match snd (rl_body s flush) with
              | LCont => rloop_fe f (fst (rl_body s flush)) flush
              | _ => True
              end
  end.

Lemma rloop_fe_S : forall f s flush,
  rloop_fe (S f) s flush = (rtrip_fe s flush /\ match snd (rl_body s flush) with LCont => rloop_fe f (fst (rl_body s flush)) flush | _ => True end).
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_hr_fe ()) [] "p'0h01fh15flushh21si002bsi011xp;2p;3g00PQj26Tg00R0j25Tg001ej30Tg005Aj31Tg00SPj34Tg007=j22Tg007Xj23Tg0082g008QR0g00::p-0R1f1R2f0R3'6g00:XR4P11523R29004f2A1042;43g00<:R3P3n011010003000010100'2'3W1W2W0o"). Qed.

Definition rtail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Definition rtail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => rtail_fe1 (fst (deflate_rle_loop f X flush)) flush end.

Lemma rtail_fe_S : forall flush f X,
  rtail_fe flush (S f) X = match snd (rl_body X flush) with
                           | LCont => rtail_fe flush f (fst (rl_body X flush))
                           | LBreak => rtail_fe1 (fst (rl_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_hr_fe ()) [] "p'0h01pi001ph11Xh22bsi012bsh31fh45flushh51oi021oh62s'i031bi041di051li061si071xp;2p;1p;3p;4p;6g00<VR0j29Tg00R0j2=Tg00=6R1j1>Tg00Toj32Tg00?Aj1ETg00?cj45Tg00@Cj2?Tg00VWj23Tg007Xj28Tg00X7j2DTg00Y_j2CTg001Gj6ATg00EQj1@Tg00[Bj3:Tg001ej3;Tg005Aj3<Tg00GOj3BTg008QR2f1R3f0R43;p=0f2R5=<23/34p=1g00:XR6=;24p=7A<264p=6p-0R7?B34p=4g00::g00821926R81=45R9P1g00GiR:P7%>:R;P0P2P6192;R<P4P6P<P4f4R=f5R>723P2P;P3%E:R?C5R@P2P;P51?:4RAC5RBn011020003000010101n2001107000120106102RC'0g00<:RDf3RE91;Cn10110700021010300P6P71=3ERC#7P1P:P7%6CRC=25ERF,0;PDA1;FEn1011070002101030013CEPDn011070003000010101'4X08P9P8P0P2P6P1P:P7P0P2P6P<P4P6P<P4f6R092>3P@PBn011020003000010101n2001107000120106102R>,0;PDA1;>=n10110700021010300P6P7%74P1P:P7%64R>=2E=R8,0;PDA1;8=n1011070002101030013>=PDn011070003000010101'4P4P6P1P:P7P6P<P4f7R>f8R=725R8P2P;P5P?C5P2P;PEPAC5n011020003000010101RA,0;PDA1;A=n10110700021010300P6P7P4P1P:P710;8PDA1;8=n10110700021010300135=PDn011070003000010101'4P4P1P:P7A203>R=,0;PDA1;=>n10110700021010300,87133>,87187DX2:P4O1n011050003000010101P1P:P7P6P<P4P=P@PBn011020003000010101RB,0;PDA1;B>n10110700021010300P6P7P2P6P3P4C5RB#7P1P:P7%6BRB=20>R0,0;PDA1;0>n1011070002101030013B>PDn011070003000010101'4eX56X62P3P4O2n2001100000121104105b01D451C45EAP1P:P7%@3RB?245R>,0;PDA1;>5n10110700021010300P6P7%79R>P1P:P7%69R9=235R:,0;PDA1;:5n101107000210103001395R:PDn011070003000010101'4eA:5B4P6P7P>A:539P:PDn011070003000010101'4eX12W3W4o"). Qed.

Definition rle_fe (d : deflate_state) (flush : Z) : Prop := rloop_fe (lz_fuel d) d flush /\ rtail_fe flush (lz_fuel d) d.

Fixpoint rbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (rl_body s flush) with
              | LCont => rbs_ok f (fst (rl_body s flush)) flush
              | _ => True
              end
  end.

Lemma rbs_ok_S : forall f s flush,
  rbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (rl_body s flush) with LCont => rbs_ok f (fst (rl_body s flush)) flush | _ => True end).
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_hr_fe ()) [] "p'0h01fh15flushh21si002bsi011xp;1p;2p;3g00IMj13Tg00J2j11Tg00JPj10Tg00K5j24Tg00KRj1=Tg00Koj1;Tg00MWj2:Tg00N3j25Tg007=j22Tg00R0j26Tg001ej37Tg005Aj38Tg00\aj39Tg007Xj2<Tg0082g008QR0g00::p-0R1g00OlR2#3#1%02#0#0#0#3#1'4R2#=f1R3#;R4':1542'2g00:XR4P1f0R1,63R39704f2A8043;91g00<:R1P1n011010003000010100'2'<W1W2W0o"). Qed.
