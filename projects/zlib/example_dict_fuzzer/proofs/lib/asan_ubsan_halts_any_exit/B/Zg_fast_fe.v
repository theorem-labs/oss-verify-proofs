(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay RefDeflFast6 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_fast_fe () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3sndc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zg_fast_fe8ftrip_feC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<RefDeflFast67st_bodyC47Corelib4Init9Datatypes3fstc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zg_fast_fe8floop_feI47Corelib4Init5Logic3and00K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlk8loop_out00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlkAdeflate_fast_loopK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zg_fast_fe9ftail_fe1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z:DeflateBlkAdeflate_fast_bodyC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<RefDeflFast6Ddeflate_fast_body_eqK47Corelib4Init9Datatypes3nat02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zg_fast_fe8ftail_feI47Corelib4Init5Logic2eq00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3oppC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zg_fast_fe6fbs_okK47Corelib7Numbers7BinNums8positive03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition ftally_fe (s3 : deflate_state) : Prop :=
  snd (st_tally s3) = true -> fb_entry (fst (st_tally s3)) 0.

Definition ftrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (st_fill s flush) = None ->
  let s1 := fst (st_fill s flush) in ftally_fe (st_match (fst (st_hash s1)) (snd (st_hash s1))).

Fixpoint floop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => ftrip_fe s flush
           /\ match snd (st_body s flush) with
              | LCont => floop_fe f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma floop_fe_S : forall f s flush,
  floop_fe (S f) s flush = (ftrip_fe s flush /\ match snd (st_body s flush) with LCont => floop_fe f (fst (st_body s flush)) flush | _ => True end).
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_fast_fe ()) [] "p'0h01fh15flushh21si002bsi011xp;2p;3p10000p4p70R0p1001Gp4p710p8P0g001eR0p4p710p8g002Bj26Tg003bj25TP0j30Tg005Cj31Tg005`j34Tg007@j22Tg007[j23Tg0085g008TR0g00:=p-0R1f1R2f0R3'6g00:[R4P11523R29004f2A1042;43g00<=R3P3n011010003000010100'2'3W1W2W0o"). Qed.

Definition ftail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (tail_st s1) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (tail_st s1) 0).

Definition ftail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_fast_loop f X flush) with Some _ => True | None => ftail_fe1 (fst (deflate_fast_loop f X flush)) flush end.

Lemma ftail_fe_S : forall flush f X,
  ftail_fe flush (S f) X = match snd (st_body X flush) with
                           | LCont => ftail_fe flush f (fst (st_body X flush))
                           | LBreak => ftail_fe1 (fst (st_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_fast_fe ()) [] "p'0h01pi001ph11Xh22bsi012bsh31fh45flushh51oi021oh62s'i031bi041di051li061si071xp;2p;1p;3p;4p;6g00<YR0j29Tg003bj2=Tg00=9R1j1>Tg00=[j32Tg00?Dj1ETg00?fj45Tg00@Fj2?Tg00@hj23Tg007[j28Tg00BIj2DTg00D2j2CTg001Gj6ATg00E`j1@Tg00F?j3:Tg001ej3;Tg005Cj3<Tg00G_j3BTg008TR2f1R3f0R43;p=0f2R5=<23/34p=1g00:[R6=;24p=7A<264p=6p-0R7?B34p=4g00:=g00851926R81=45R9P1g00H9R:P7%>:R;P0P2P6192;R<P4P6P<P4f4R=f5R>723P2P;P3%E:R?C5R@P2P;P51?:4RAC5RBn011020003000010101n2001107000120106102RC'0g00<=RDf3RE91;Cn10110700021010300P6P71=3ERC#7P1P:P7%6CRC=25ERF,0;PDA1;FEn1011070002101030013CEPDn011070003000010101'4X08P9P8P0P2P6P1P:P7P0P2P6P<P4P6P<P4f6R092>3P@PBn011020003000010101n2001107000120106102R>,0;PDA1;>=n10110700021010300P6P7%74P1P:P7%64R>=2E=R8,0;PDA1;8=n1011070002101030013>=PDn011070003000010101'4P4P6P1P:P7P6P<P4f7R>f8R=725R8P2P;P5P?C5P2P;PEPAC5n011020003000010101RA,0;PDA1;A=n10110700021010300P6P7P4P1P:P710;8PDA1;8=n10110700021010300135=PDn011070003000010101'4P4P1P:P7A203>R=,0;PDA1;=>n10110700021010300,87133>,87187DX2:P4O1n011050003000010101P1P:P7P6P<P4P=P@PBn011020003000010101RB,0;PDA1;B>n10110700021010300P6P7P2P6P3P4C5RB#7P1P:P7%6BRB=20>R0,0;PDA1;0>n1011070002101030013B>PDn011070003000010101'4eX56X62P3P4O2n2001100000121104105b01D451C45EAP1P:P7%@3RB?245R>,0;PDA1;>5n10110700021010300P6P7%79R>P1P:P7%69R9=235R:,0;PDA1;:5n101107000210103001395R:PDn011070003000010101'4eA:5B4P6P7P>A:539P:PDn011070003000010101'4eX12W3W4o"). Qed.

Definition fast_fe (d : deflate_state) (flush : Z) : Prop := floop_fe (lz_fuel d) d flush /\ ftail_fe flush (lz_fuel d) d.

Fixpoint fbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (st_body s flush) with
              | LCont => fbs_ok f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma fbs_ok_S : forall f s flush,
  fbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (st_body s flush) with LCont => fbs_ok f (fst (st_body s flush)) flush | _ => True end).
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_fast_fe ()) [] "p'0h01fh15flushh21si002bsi011xp;1p;2p;3g00I]j13Tg00JBj11Tg00J`j10Tg00KEj24Tg00Kbj1=Tg00L?j1;Tg00Mgj2:Tg00NCj25Tg007@j22Tg003bj26Tg001ej37Tg005Cj38Tg00N_j39Tg007[j2<Tg0085g008TR0g00:=p-0R1g00P=R2#3#1%02#0#0#0#3#1'4R2#=f1R3#;R4':1542'2g00:[R4P1f0R1,63R39704f2A8043;91g00<=R1P1n011010003000010100'2'<W1W2W0o"). Qed.
