(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/coturn/FuzzStunClient/proofs/lib/Common/ZStores.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 7 of its 46 lines of code are new or changed and 97 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec CatExec SeqExec StepTac MemSplit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZStores () := "C47Corelib4Init9Datatypes3fstC46Stdlib5Lists4List7forallbC46Stdlib5Lists4List2InC47Corelib4Init5Logic6eq_indC47Corelib4Init9Datatypes8list_indI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list02C47Corelib4Init9Datatypes4andbI47Corelib4Init5Logic3and00C46Stdlib4Bool4Bool=andb_true_iffI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6of_natc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS7ZStores6iota_ZC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z6eq_decC47Corelib4Init5Logic3notI47Corelib4Init6Specif7sumbool00K47Corelib7Numbers7BinNums1Z02K47Corelib4Init5Logic2or01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega5Tauto8GFormula07K47Corelib4Init5Logic2or02C47Corelib4Init9Datatypes7nat_indC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith4Znat5Nat2Z8inj_succC46Stdlib9micromega8ZifyInst7Inj_Z_ZI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C46Stdlib5Lists4List7existsbC47Corelib4Init9Datatypes3orbC46Stdlib4Bool4Bool=orb_false_iffK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2ex00C46Stdlib4Bool4Bool<orb_true_iffK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC46Stdlib5Lists4List=repeat_length".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Definition zeros (n : nat) : list byte := repeat (Z_to_bv 8 0) n.

Fixpoint zstores (m : word -> option byte) (d : word) (ws : list (Z * nat)) : word -> option byte :=
  match ws with
  | [] => m
  | (o, n) :: ws' => zstores (wbytes m (Z_to_bv 64 (bv_unsigned d + o)) (zeros n)) d ws'
  end.

Definition covers_off (i : Z) (on : Z * nat) : bool :=
  (fst on <=? i) && (i <? fst on + Z.of_nat (snd on)).

Definition ws_inb (ws : list (Z * nat)) (N : Z) : bool :=
  forallb (fun on => (0 <=? fst on) && (fst on + Z.of_nat (snd on) <=? N)) ws.

Fixpoint iota_Z (i : Z) (k : nat) : list Z :=
  match k with O => [] | S k' => i :: iota_Z (i + 1) k' end.

Definition ws_cover (ws : list (Z * nat)) (N : nat) : bool :=
  forallb (fun i => existsb (covers_off i) ws) (iota_Z 0 N).

Lemma forallb_In : forall {A} (f : A -> bool) l x, forallb f l = true -> In x l -> f x = true.
Proof.
ltac2:(KReplay.run1 (kr_t_ZStores ()) [] "h01xh11Hh23Hinh31lh42b1h52b2h61Ah72H0h82Hlh92Hyh:2IHh;1fh<1yp;1p;3p;2p;6p;5p-1R0p10000R1p4p710p8P0P1p4p7210p8P0g000MR0p4p710R1p8p200R2g000iR3p4p710p8P2g001@R4p4p710p8P2g001\R5p4p710p8P2P1p8g002>j15TP0j31TP3j32Tg002^j18Tg003>j2<Tg003]j37Tg004=j26Tg004[R3j23Tg0056j2;Tg005Wj34TP4j69TP5j5:Tg0061R5f0R4g006Q34p=0P5\4f1R0#5f2R1%51f3R6f4R7?160#0f5R8?201P8P1O1#0[[]0W3%869161#0%879270P7P1O1#0/<4W2W1X01%56A1870#0f6R9?201P9P1O1#0[[^07A79619198#0f7R:A7:76720P31604#0%01R7%00R;'3[R<%04,3;1610#0R;[%06/37\;1;04P0n2001000000120000000X55X45P<^55^45P4f8R5P9O1R<f9R;?158R7P1O3%0<%07'3P3P;P:O1#0f:R:?1;9#0P:P8O1#0P4f;R3P;O1#0f=R7f<R<;1;#0g0071f>R=?435A2=5:P=P;O1#0P9f?R9?4<;f@R<P7P<P4O1#0X0<P6P:P4E9W1P4O1A29;3P3P:P1P4O3W2P4O1n200100000021000010000W8W9P0P4O2n2001000000120000000b1b7W2W1X08W:W3X<1P4D:W3W;X62o"). Qed.

Lemma iota_Z_In : forall k i z, i <= z < i + Z.of_nat k -> In z (iota_Z i k).
Proof.
ltac2:(KReplay.run1 (kr_t_ZStores ()) [] "p'0h04__x1h14__x2h21xh31ih41kh51zh62Hzh73Hz0h87__arithh94__ffh:4__p1h;8__varmaph<5__with=4__x3h>1ni001nh?2IHh@4cstrhA1ei011ehB1mhC1si021shD1yp;2p;1p;3p;4p;6p;<p;Bp;7p;8g007Kj24Tg007gR0j11Tg008Gj28Tg000ij39Tg009_R1j20Tg00:<R2j25Tg004[j2ATg00:Xj1@Tg00;6j4QTg00;Yj2=Tg00<3j6ITg00<\j4KTg002^j1\Tg002>j1[Tg00=Cj2HTg00=aj1XTg00>?j4GTg00>]j1WTg00?;j1VTg00?fj2DTg00@Ij1UTg00@nj4;Tg00AYj2FTg00B<j3:Tg00B_j1PTg00CAj6OTg00Cej2NTg00DGj2RTg005Wj37Tg00E3j3STg00ERj4TTg00FDR3j1ETg00Fcj2kTg00GCj1BTg00G\R4j2jTg00H<j1iTg0071j2hTg00HZj3gTg00I4j1^Tg00IYj1]Tg00J>j6_Tg00Jbj3`Tg00K<j4aTg00K]l<CTg00LBlBbTg00Lhl<cTg00MMj7dTg00N1j7ZTg00NUj8YTf3R5f2R6f1R7f0R8'0'5'Ap=2g00O9R9/=8p=3g00OWR:P9P9P9P0P0P5P6P7g00P6R;g00PUR<P8M<Cp=MP9P9P9P9P9P9P1P8P7P6P1P5f4R1f5R=f6R>f7R?f8R@f9MBbp=LP9P9P2P?P2P>P=P1P5P6P7P8M<cp=JP7g00Q3R2g00QRRAPAg00R2RBP8g00RRFdp=6P9P7g00S2P8C;p=?P6P2PAPAPBP7P8FZp=>P5P2PAPAPBP6P7P8GYp=<P:P:P9P9P3P0P0P5g00SYP6P7P8M<Cp=fP:P9P9P9P0P0P=P1P5P6P7P8M<Cp=e1478R0P8P7%16C218659997[^59^39R3X4:P0P8P7%1;RCC21467RD106CRE,57RF'APDP7P6P<C2RGPDPFPDP8X29RFP<O1RH,06RI,57%@DPF1578#@XD9X29RDP7P7%37PEPIPFPFPFP9P9g00T=1078CQ#3XB9X>9RIP6P6%36PCPHPFPF%18#3X2:RH1=9<CMM:LGJEIP8CKPGp-0RGg00TaRC#\RE%[CRCP91H96RJP7%X9CG%W9RK%V9RLP9g00UMRM,D9RNg00V2RO%UM,D9RPC;,6LRQ1F9<9:9N,?P,6L5>L%PARRPLP2PAPAPBP1EOC<1NLBRSP8P6g0061RTg006QRU'=1R86=7TUdAS9<7CTRUb9b;b<X09X19W:1487RTP7P8P<C2P5[^09^19^:GP8181;9995P5P1P7O4b8b7W6X59X39P0P8P7%E5#1C21k67A7967R0%B0'jP4A7956R4%B4A7915R4%iMR0,01/8>9995'hP8A79=1R;10=0RG/8?9991RV;g8XA4P8O1%B4P>PGP114=1RG%E?R>#1R4,0=RW,51RX'APGP1P=%1?RY/00C2RZPGPXPGPF1080X29RXPYO1R[O1R\,0=R],51%@GPFPDP1P1%31PWP]PFPFPFPIP=P=%3=P4P\PFPFPHP>P[PXP?PY%3YCfEeM:LGJEIP5CKPZ%^@%1@,4<PEPCP9PJP71H95CGPKPL%]M,D9RM1F90RK5:99:9N,?P,6L9>LQPRPLPLP2PAPAPBP9PNg00VYPPC;,6LE_PRP9A:9NKRKPOPPC;,6LA:9KM,?P,6L5>LC<C<PSPUb9b;b<X09X19X=9PTP7P81060R0C2A7976g00W@[1405P5P0P1C2[[^09^19^=9P8f:#1P?P@P6P5O5b8b@b7O39`;VW>P8O1n200110200021010111100bC%E1,869997eW6X59X39X?3X4:P8CaX4:o"). Qed.

Lemma existsb_false_forall : forall {A} (f : A -> bool) l,
  existsb f l = false -> forall x, In x l -> f x = false.
Proof.
ltac2:(KReplay.run1 (kr_t_ZStores ()) [] "h01xh11Hh23Hinh31lh42b1h52b2h61Ah72H0h82Hlh92Hyh:2IHh;1fh<1yp;1p;3p;2p;6p;5p200R0g000iR1p4p710p8P0g001@R2p4p710p8P0g001\R3p4p710p8P0g00W]R4p4p710p8g002>j15TP4j31TP1j32Tg002^j18Tg003>j2<Tg003]j37Tg00X9j26Tg004[R1j23Tg00XVj2;Tg005Wj34TP2j69TP3j5:Tg0061R3f0R2g00Y734p=0P3\2f1R4#5f2R5%55f3R6?152#0f4R7f5R8?225P8P4O1#0[]0[W3%859154#0%879272P7P4O1#0/<2W2X06W1%56A1762#0f6R9?225P9P4O1#0[^08[A78549187#0f7R:A7:76722P11642#0%05R;%04R<'3[R=%02,3<1654#0R<[%06/3;\<1;42P4n2001000000120000000X53X43P=^53^43P2f8R3P9O1R=f9R<?138R8P6O3%0=%08'3P1P<P:O1#0f:R1?1<9#0P1P7O1#0P2f;R7P<O1#0f=R8f<R=;1<#0g0071f>R;?47:A2;:1P;P3O1#0P9f?R;?4=3f@R=P8P=P2O1#0X0=P6P<P2E9W1P2O1A2;37P7P5P<P2O3W2P2O1n200100000021000010000W8W9P4P2O2n2001000000120000000b1b7W2X09W1W:W3X<5P2D:W3W;X60o"). Qed.

Lemma existsb_true_exists : forall {A} (f : A -> bool) l,
  existsb f l = true -> exists x, In x l /\ f x = true.
Proof.
ltac2:(KReplay.run1 (kr_t_ZStores ()) [] "p'0h01xi001xh11Hh21lh32H0h42b1h52b2h61eh71Ah83Hinh92Hlh:2Hxh;2Hyh<2IHh=1fh>1yi011bp;1p;3p;2p;6p;4p;5p200R0g000iR1p4p710p8P0g001\R2p4p710p8P0g00W]R3p4p710p8g002>j19TP3j32Tg00YWR3j24Tg002^j18Tg001@j6?Tg003>j2>Tg003]j33Tg00X9j2:Tg0071R4j26Tg00Z1j2=TP1j35Tg005Wj37Tg00;Yj2DTg00HZj3CTg00ZQj4<Tg00Zlj4;Tg00Jbj3BTP2j5@Tg004[R2j2ATg0061R1f0R5g006QR637p=0f3R7f2R8f1R935/A5p=1P1\5%99P8%98A2785#0f4R:f5R;P5P8P:P5O1#0R<C1X0:'4[W2%889289#0P1%879278P1p-0P5g00W@R=g00[Fn0110100020000X61g00[bP6P5E?P=P;P5%8;P<C1X0:,4:/>5b3W1%97A2:75#0f6R<P5P8P;P5O1R=#0C1X0;,4;[A3;8992;:#0P21:95#0%08R6%09R>'6[R?%05,6>1:89#0R>[%07/66\>1=95P9n2001000000120000000X51X41P?^51^41P5P<P:O1R1f7R??2<7R>P9O3%01%0>'6P4P?P;O1#0f8R4?2?:#0f9R>f:R1P5A31?<R6P>P5O1#0C1X0>'4P5P4P<O1#0P1f;R@P5A3@4?P1P5O1#0RAC1X01P?A51?6P>P?O1#0A71??A51?<1D1?3CP5C<C;W;P5O1A2>4;#0P=P@P5P?PAC1X01,41P3P@f<R3P5P4P@P5O1#0C1X0@f=R4P5A341>P3P5O1#0C1X03,43P5f>R3P5P1P4P5O1#0C1P2f?R2?59@P3P9O1#0f@R@fAR1P5A3134P@P5O1#0C1X0@'4P5A5174P1P:O1#0fCR:fDR7P5A371@P:P5O1#0C1X0:P;A3:@295:;fBP;O1#0A7:@;A5:;2;B9P5C<C;W:W8P9P5O2n2001000000120000000W1X04P9P5O2n2001000000120100000b6W9P5O1n200100000021000010000b1b3W1W<W2X>8P5D@W2W=X70o"). Qed.

Lemma length_zeros : forall n, length (zeros n) = n.
Proof.
ltac2:(KReplay.run1 (kr_t_ZStores ()) [] "h01np;1p;2p;3g00@Ij10Tg00\>j14Tg00\\j12Tg00]?j21Tg00]ej33Tg00OWg00UM#0#0#0#4R0#2g00PU,10f033W0o"). Qed.

Section Cover.
  Variable d : word.
  Variable N : Z.
  Hypothesis Hnw : bv_unsigned d + N < 2^64.

End Cover.
