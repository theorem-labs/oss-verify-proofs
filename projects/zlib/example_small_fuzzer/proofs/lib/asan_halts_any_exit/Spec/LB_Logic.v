(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/Spec/LB_Logic.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 40 of its 141 lines of code are new or changed and 49 lines of the source are left out. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad MSafe Relim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Prog.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_LB_Logic () := "c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic3twlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree9itree_indI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5itree00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5itree01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5itree02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic:node_noerrI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes5nstepc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic4liveC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree4respI4ELinuxProcessSemantics?LinuxProcessSem5State5event00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree4bindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5tsafeK47Corelib4Init5Logic4True01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic4etwlc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic8twl_monoI:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree3Exc3exc00I47Corelib4Init5Logic4True00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic8twl_bindC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5ebindK:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree3Exc3exc01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic9twl_noerrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4mretc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic9etwl_monoC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5MSafe4assnc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic:etwl_ebindC47Corelib4Init9Datatypes3fstc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic6mspecLC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad1MI47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad5mbindK47Corelib4Init9Datatypes4prod01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic=mspecL_conseqC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4munrI47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4mgetC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4mupdI47Corelib4Init9Datatypes4unit00K47Corelib4Init9Datatypes4unit01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad4msysI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes6option02K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree3Exc3exc02I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad5mloopc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic;mspecL_bindc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic:mspecL_retc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic;mspecL_munrI47Corelib4Init9Datatypes3sum00K47Corelib4Init9Datatypes3nat02C47Corelib4Init9Datatypes7nat_indI47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec8LB_Logic:etwl_noerr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition live (mo : Model) : Z := vm_live_bytes (m_vmmaps mo).

Definition node_noerr (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags Prog.MAP_FIXED_Z = 0 ->
      forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | _ => True
  end.

Fixpoint twl {R} (B : Z) (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => node_noerr n mo /\ forall rsp mo' evs, nstep n mo rsp mo' evs -> live mo' <= B /\ twl B (k rsp) mo' P
  end.

Lemma twl_mono : forall {R} B (t : itree node R) mo (P P' : R -> Model -> Prop),
  twl B t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twl B t mo P'.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) [] "h03evsh13mo'h23rsph31Ph42P'h52moh61Hh71rh82HPh91th:1Bh;2HBh<2Hkh=2Hnh>3Hsth?2IHh@1RhA1ahB1khC3mo1hD1np;2p;5p;3p;4p;1p;6p200R0g0000R1p4p710p8P0g001GR2p4p7210p8g002`j26TP1j50Tg0047j39Tg005Nj48Tg006ej25Tg008Cj1;Tg008cj54Tg00:8j13Tg00;Pj21Tg00;lR1j22Tg00<Gj47TP2j6:Tg00<bg00=@R2f1R3'6P2f2R41624g00>VR5f4R6p-0\5R7[R8f5R9P7[R:f6R;P9f3R<P4P3D0f7R=P6P3f0R>O2P6P4P3O2[^C5R?]7R@f8RAP=P9P6P4D0[[]4]3]5W9P;P9A92;<P4P3D0P>P9P6P3O3PAP=A92A9P6P4D0eX8@W6X4:X38X55X74g00?LR81626[P7\;R:P7\=R7PAP=P6P<O1P4P3D0f9R@P?]7R?f:RBP@P;P9O1P6P4D0[[]4]3^55\8PAP=P2PAP9P6C8P4P3D0P115=6g00@`#;RCPBP=P4P3P>D4%34RDf=RE'1f>RFPEPBP<O1P4P=D0'2[]0^15^2815A9f;RGPAP4P3P>D411DFf?RHPFPGP<O1P4P=D0'2[^0C^15^28'2P315@;PEPBP4P3P>D4f@RI,1DfARJPIPEP<O1P4PBD0'2[^0C^15^2815GAPFPGP4P3P>D4RK11DJRDfBRLPJPFP<O1RFP4PBD0'2[^0C^15^28P3P6P<P4P3P>O4PLPJPFP4PGD0,2DP1%3</1LfCR1PLPHP6O1P<f<R<D0%36/11fDRDP1PIP9O1P6P<D0'2P>%39/1DfFRDfEPLP=O1P;PHD0%3=/1DfGPDP1PAO1P=PHD0P3PLPAP=PIPHP>PEO6C7W<W;P3P>O2n2001000000120000000bAX>KX0CX15X28C7W6W=P3P>O2n2001000000120000000PBP@P2PBP=P;C8P6P4D0eX8?W6X47X3:X55W?WBXD2P>E:W9W:X@0o"). Qed.

Lemma twl_bind : forall {A R} B (t : itree node A) (f : A -> itree node R) mo (P : R -> Model -> Prop),
  twl B t mo (fun a mo1 => twl B (f a) mo1 P) -> twl B (ITree.bind node t f) mo P.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) [] "h01ah13mo1h23evsh33mo'h43rsph51Ph61fh72moh81Hh91th:1Ah;1Bh<2HBh=2Hkh>2Hnh?3Hsth@2IHhA1RhB1khC1nhD1rp;2p;5p;3p;4p;1p;6p200R0g0000R1p4p710R2p8P0g001GR3p4p7210p8P0g00AVR4p4p7210p8p201R5P2p8P5P4p4p73110p8g002`j25TP1j50Tg0047j39Tg005Nj4:Tg006ej27Tg008Cj1<Tg008cj56Tg00:8j14Tg00;Pj21Tg00;lR1j23Tg00<Gj48TP3j6;TP4j5=Tf7R4f6R3g00=@R2f5R6f4R7f3R8f2R9D=f1R:f0R;D0p=2g00<b1529P2P815281527\7R<g00>VR=p-0\=R>\6R?P4P6P8P:f8R@P4P7P:O1RAP;P9D0X1=X04RBD0P4P3P@P4P7P8P9P:G2[]5]7]6W9P4P6A9248P:PBD0P;P4P3P@P4A92@7P8P9P:G2eW8X5?X7=X6<XD8g00?LR<1526[1523\3R?P>\4R>f9RBP4P7P8O1P:f:RCPBPAP;P9D0X1=X0BRAD0PBP@PCPBP6P7O1P8P9P:G2[]5^7=]6\<PBP4P2PBP6P7C:P:PAD0P11739g00@`#<RAPBP6P9P:P;D6%49RDf<RE'1f>RFPEPBP8O1P9f?RGPFPBP:O1P;P4D0X1=X0FD0'3[]2^3=^4<1748PCP3P9P:P;D6f=RH,1DPFPHPGPFPCP8O1P@P9P3G2'3[^2A^3=^4<'3P;17@7PEP@P9P:P;D611DGfARIPGPEP8O1P9fBRJPIPEP:O1P;PCD0X1=X0ID0'3[^2A^3=^4<17C3PHPBP9P:P;D6RKf@RL,1DRDPIPLPJPIPHP8O1RMf;RNP9PBG2'3[^2A^3=^4<P:P7P8P9P:P;O4PJPLPMP9fCRMPJPHP:O1P;PND0X1=X0JD0,3DP1%48/1IPMPIPFP7O1P8fDR1PMPFP:O1P;PED0X1=X0MD0%47/1JPMPJP1PMPGP6O1PHP7PNG2'3P;%46/1MfFRMP1PIP4O1P3fGR1PMPIP:O1P;PGD0X1=X0MD0%44fERG'1PMPGP1PMPJP@O1PLP4PFG2P:PIP@PLP4PFP;O5C8W=W<P:P;O2n2001000000120000000b0X?KX2AX3=X4<C8W8W>P:P;O2n2001000000120000000PBP@PCPBP2PCP3P6C:P8P9P:G2eW8X5>X7=X6?W@WBXC2P;E;W9W;XA5X:0o"). Qed.

Lemma twl_noerr : forall {R} B (t : itree node R) mo P, twl B t mo P -> tsafe nstep node_noerr t mo.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) [] "h03evsh13mo'h23rsph31Ph42moh51Hh61th71Bh82Hkh92Hnh:3Hsth;2IHh<1Rh=2_Hh>1ah?1kh@1nhA1rp;2p;5p;3p;4p;1p;6p200R0g0000R1p4p710p8P0g001GR2p4p7210p8P0g00BjR3p4p741110p8g002`j27TP1j50Tg0047j38Tg005Nj49Tg006eR1j25Tg008Cj1<Tg008cR4j53Tg00:8j16Tg00;Pj22Tg00;lR5j24Tg00<Gj4;TP2j6:TP3j6=Tg00=@R3P4P1f2R1f1R4f0R2E=p=1g00<b1734P3P11731g00>VR6f4R7p-0\6R8[R9f5R:P7P1P4P2D0f6R;f3R<;11[]3]4W6P:P7A83:1P4P2D0g00D?A83;<=1;1eW5X39X46XA1g00?LR91737[P8\;R8f7R=P;P<P1O1P4P2D0f8R>P7P<O1;11[]3^46\9P=P;P3P=P7P<C9P4P2D0P515:1g00@`#<R?P>P:P1P4P2D3%61R@f;RA'2f<RBPAP>P<O1P1P:D0'4[]0^16^2915;<f9RCP;P1P4P2D3f=RDPCP<O1;11[^0?^16^29'4P215=7PAP>P1P4P2D3f>RE,2@f?RFPEPAP<O1P1P>D0'4[^0?^16^2915C;PBPCP1P4P2D3RAf@RGPBP<O1RB;11[^0?^16^29P4P7P<P1P4P2O412@FPGPFPBP1PCD0'4P5%6</2GfAPGPDP7O1P<f:D0fBR<PEP:O1;17P2%6:/2<fDfCPGP=O1P;PDD0PGP>P=PEP2O4W8W=P4P2O2n2001000000120000000b>X:AX0?X16X29C;W5W9P4P2O2n2001000000120000000P3P>P:P7C9=1>1eW5X38X46W;W?X@3P2E:W6W7X<0o"). Qed.

Definition etwl {A} (B : Z) (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twl B t mo (fun r mo1 => match r with Unr => True | Ok a => Q a mo1 end).

Lemma etwl_mono : forall {A} B (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwl B t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwl B t mo Q'.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) [] "p'0h03mo1h11ri001rh22H0h31ai011ah41Ah51Bh61Hh72HQh81Qh92Q'h:2moh;1ti021ep;1p;2p;5p;8g00D[R0p4p710R1p10000p4p710p8p200R2g00F3R3p4p710p8P2P1p8g00GOR1j11Tg002`j23TP0j50TP3j82Tg00<bg00=@f1R3#1'3g00>VR0f3R4p-0R5\0R6[f4R7P6[f5R6P7P4f2R4P3D0f6R8P7P3f0R9O2P7P4P3O2[^00]3f7R:#1R;P8P6P7P1f9R<P5P3g00HhR=P8P9P3O2n10110000020010101X00X1;P1P<P5P3P=P6P9P3O2n10110000020010101X00X1;P3P1f8P1f:P5P3P=P:P9P3O2n10110000020010101P1f;P5P4P=P:P9P4O2n10110000020010101[^00P9P9X2=P=\=eX00P:P3P9O2R=P6P4P3P9O3W2P:P4P3O2\=eX00X3<P9O1n10110200020010101X1;G2P:P8P6P7P4D0eW7W6W9W8W:W;W5X42o"). Qed.

Lemma etwl_ebind : forall {A C} B (t : itree node (exc A)) (f : A -> itree node (exc C)) mo Q,
  etwl B t mo (fun a mo1 => etwl B (f a) mo1 Q) -> etwl B (ebind t f) mo Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) [] "p'0h03mo1h11ri001rh21ai011ah32Hah41Ah51Bh61Ch71Hh81Qh91fh:2moh;1ti021ep;1p;2p;5p;3p;8p200R0g00F3R1p4p710p8P0g00IDR2p4p710p8P0g00D[R3p4p710R4p8P0g00J`R5p4p7210p8p201R6g0000R7p4p710p8P6P2p4p7210p8P6P4p8P6P5p4p73110p8g00GOR4j10Tg002`j22TP3j55Tg00L5j13Tg0047j34TP7j51TP1j88TP2j87TP5j56Tg00<bg00=@R5f2R2#0'2f3R1%01,25[g00>VR7f4R3p-0R8\7[f6R9P3P1f1R:f7R;P9P3P:O1f0R<P2D5X07X29D5%0;R=%09R>f5R?P3P4f8R@%0@RA,25P<%3;945=P?P<O1n10110000020010101X1=P2P4P@P8P:g00HhRBP3P<P:O2n10110000020010101X07X1>P=P?P3P2P4f9R>P8P:PB%0>RCP@P9P<O1RDP:P4f;REP8P:PBP;P<P:O2n10110000020010101X07X1CRFD1n10110000020010101X07X1=PAP;P4P>125CP:%3@945APDn10110000020010101P<P4f:RDP8P:PBP9P<P:O2n10110000020010101X07X1AD1X07X2=P<P4P@P4PDP8P:PB%0DRAP>P;P<O1P:P4f<P8P:PBP@P<P:O2n10110000020010101X07X1ARGD1n10110000020010101PAP>P4PE%0ERE,25P2%3D945AP@P<O1n10110000020010101P:PGD1[^07P<g00D?PCP@%3>945CP:PFD1eX3BX07PAP>P;P:O1P<PGD1P<PEPDP@P2O1P:P4f=P8P:PBP>P<P:O2n10110000020010101X07X1ED1eW3X07X2>P<O1n10110200020010101X1=G8G7P9P?P5P;P9P3P1D6P2P:D5eW7W8W:W9W;W5X66X40o"). Qed.

Lemma etwl_noerr : forall {A} B (t : itree node (exc A)) mo Q, etwl B t mo Q -> tsafe nstep node_noerr t mo.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) [] "p'0h01Ah11Bh21Hh31Qh42moh53mo1h61ri001rh71ti011ap;1p;2p;5p;6p200R0g00MNR1p4p710p8P0g00D[R2p4p710p8P0p100Bjp4p741110p8g00GOR3j10Tg002`j23TP2j52TP1j61Tg00<bg00=@f1R1#0'3g00>VR2f3R4p-0R5\2[f4R6P4f2R7P1f0R8D2f5#0R9P6P4P7P3f7P5P1g00HhP6P8P1O2n10110000020010101X52X69P8E1W2W3W4W7W1X00o"). Qed.

Definition root_noerr {R} (t : itree node R) (mo : Model) : Prop :=
  match t with Ret _ => True | Vis n _ => node_noerr n mo end.

Fixpoint flat {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => forall rsp, match k rsp with Ret _ => True | Vis _ _ => False end
  end.

Section MSpecL.
Context {St : Type}.
Variable B : Z.

Definition mspecL {A} (P : assn St) (m : M St A) (Q : A -> assn St) : Prop :=
  forall s mo, P s mo -> etwl B (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspecL_ret {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecL P (mret a) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Ah31Hh42HPh51Ph61Qh71ah83mo'h91pp;1p;2p;4p;3p;5p,2StR0p4p300R1g00NkR2p4p710p8P1p10000p6051002p8P1g00D[R3p6051002R4p8P1p100P@p6051002p8P1g00Q]R5p4p710p8P1p100S2R6p6051002p8P1P6p60521001p8P1g00TPR6p4p7210p8P1g00TmR7p605311001R8p8P1p100J`p4p7210p8P8p100VGp4p7210p8P8P4p8P8P6p4p710p8p200R4P2p4p7210p8P4P8p8P5j17Tg00WYj26TP2j40j33TP6j31Tg00X9j35TP3j52TP7j44Tf0R7%70R3f2R6P3[g00>VR3f3R2f1R5P7O2P2f5P6P5O3[]0^10f4R8P5P7O2P2P6P5P7O3f7R1/60R9p,1BP0P1f6R1P6C0P5P1f9R1?105A5105P7O3X83X99D2eW4X03X10P8P6A3082P5C4eW3W6W5W7X24o"). Qed.

Lemma mspecL_bind {A C} (m : M St A) (f : A -> M St C) (P : assn St) (Q1 : A -> assn St) (Q : C -> assn St) :
  mspecL P m Q1 -> (forall a, mspecL (Q1 a) (f a) Q) -> mspecL P (mbind m f) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h01pi001ph13mo'h21ai011ah33mo1h41Ah51Ch62H1h72HPh82Hfh92Hmh:1Ph;1Qh<2Q1h=2a0h>1fh?1mh@2mohA1si021shB2s1p;2p;1p;4p;3p;5p;8p;6p200R0g00VGR1p4p7210R2p8P0g00XVR3p4p7210p8P0g00P@R4p6051002p8P0g00S2R5p6051002p8P0g00TPR6p4p710R7p8P0g00TmR8p605311001R9p8p201R:P2p8P:P3p4p73110p8P:g00D[R2p6051002p8P:P5p60521001p8P:P7p8P:P9p8P1j26Tg00Q]j1;TP8j44Tg00WYR8j22TP6j31Tg00X9j30TP2j53Tg00Ylj45TP4j8:TP5j89TP3j67j58Tp,2StR3f1R5'6f2R41634[%;3R2f4R6P2[R2f6R1P4P6P5C4f7R9P9f3R7f0R;O1f5R<P;O1P4C4]2g00>VR=P1P5P;O2f;R>/23R?f:R@/23RAp,1BRBf9RCP4O1RDPCf<RE?13;A0E3;O2X0?P5P9A1E35A0E35P;O3X1=X0ARFP?PBPDP5f8RDf=RG?135RHA0G35RGP;O3X1=X0?12E3RIPBP@PHPGO2P;PCf>RG?135A0G35P;O3RHX1=X0ID3X3=X2?P6P4P5P;O3P8PEP312G3R8PBPEf?RI?134A0I34O2P5P>f@RJ?135A0J35P;O3X1=X08D3\H^3=P;PEfAREPEP3P4P5C5RH713A0E3HP;O3P@P7P4P5P;O412E3REPBPIfBRIPIP3P7P4C5R7713A0I37O2P5PGfCR7?135A0735P;O3X1=X0ED3eW6X3=XB3X2GP5P;O2n2001100000120101102X=?G:G9PAPBP3P>P@PCPDP4E7P5PFD3eW7W@XA3P9P6P3PDP9P1P<D8P4C4eW8W9X;2W<W:W>W?X5:X40o"). Qed.

Lemma mspecL_conseq {A} (m : M St A) (P P' : assn St) (Q Q' : A -> assn St) :
  mspecL P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecL P' m Q'.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h02moh11si001sh21ai011ah33mo'h43mo1h51pi021ph61Ah71Hh82HPh93HP'h:2HQh;2Hmh<1Ph=2P'h>1Qh?2Q'h@2a0hA1mhB2s1p;2p;1p;4p;3p;8p200R0g00VGR1p4p7210p8P0g00P@R2p6051002p8P0g00TPR3p4p710p8P0g00TmR4p605311001p8P1j27Tg00Q]j16TP4j42Tg00WYR4j24TP3j31Tg00X9j30Tg00Ylj43TP2j85Tp,2StR2f0R3'7%62R1f3R5P1[f4R6P1[f5R7P5P6f1R8C2g00>VR9P7P8P3O2f7R:f2R;P8O2[]0^12f6R<P;P8P3O3P<P5P;P8O3[^09^12^2:P:P8P3O2f;/42R<p,1Bf:R=P;O1P8f9f=R>?128R?A0>28R@P3O3X39X5<f8RAP?P@P3O3X39X5<P7P;P8P6P;P8P3O3O3P4f<P2P=f>R4?128A0428P3O3P=f?R6?12;A062;P8O3[^49P3P>P;P8P3O3P=P5P;P8P3O4W7P>fAR=P=P2P;P8C3R6712A0=26P3O3P>fBR>P>P2P5P;C3R;712A0>2;P8O3[eX49XB2X24P8P3O2n2001102000120101100X@<G5W9X09X12PAP7P:P5C2eW:W8W;W?W>X=1W<WAX60o"). Qed.

Lemma mspecL_pre {A} (m : M St A) (P P' : assn St) (Q : A -> assn St) :
  mspecL P m Q -> (forall s mo, P' s mo -> P s mo) -> mspecL P' m Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Ah31Hh42HPh52Hmh61Ph72P'h81Qh91ah:1mp;2p;1p;4p;9p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8P0g00ZLR3p605311000p8P1j23Tg00Q]j12TP2j40TP3l91Tp,2StR3f0R2'3%23R1f3R4P1[f4R5f2R6P4P2C0g00>VR7P5f1R8P2O2f6R9P6P8O2[]0^13P9f5R:P5P4P6P6P8P2P:P6P8P2O3P2W3X07X13X99M91W4W5W8X71W6W:X20o"). Qed.

Lemma mspecL_post {A} (m : M St A) (P : assn St) (Q Q' : A -> assn St) :
  mspecL P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecL P m Q'.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Ah31Hh42HQh52Hmh61Ph71Qh82Q'h91ah:1mp;2p;1p;4p;9p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8P0g00ZLR3p605311000p8P1j23Tg00Q]j12TP2j40TP3l91Tp,2StR3f0R2'3%23R1f2R4P1[f3R5P1[f4R1P4P5f1R6C0f5R7g00>VR8P7P4P6P2O3P7P5P4P6O3[]0^13]9f6R9P7P1P1P5P4P6P9P6P2O2P2W3X08X13P2M91W4W5W8W7W6W:X20o"). Qed.

Lemma mspecL_munr {A} (P : assn St) (Q : A -> assn St) : mspecL P munr Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h01Ah11Ph21Qh32_Hh42moh51sp;1p;2p;4p200R0g00[mR1p4p7210p8P0g00TmR2p605311001p8g00Q]j12TP1j21TP2j40Tp,2StR2#2R1f1R3P1[g00>Vf3P3f0R1O2g00D?W3W4X52f2R4P31124P1C0eW2W1X00o"). Qed.

Lemma mspecL_get (P : assn St) : mspecL P mget (fun s' s mo => s' = s /\ P s mo).
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh22HPh31Ph43mo'h51ph62s'p;1p;3p;2p;4p;5g00Q]j1;Tg00]Bj30Tg00]\j23Tg00<Gj42Tg00WYj2:Tg00^6j29j17Tg00TPj35Tg00X9j34Tg00;lj21Tg00D[j56Tg00Tmj48Tp,2StR0#;g00>VR1f2R2f1R3f0R4O2A0022f3R5P2P3O21302P4C21:00R6p,1B1902P3A5003A4003R7500f5P7P4O2'1X41X56D6eW2W0X10P0P4%70A0023P5P3P4O2'1X01X10X60C8eW3o"). Qed.

Lemma mspecL_upd' (P : assn St) (Q : unit -> assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspecL P (mupd f) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Hh32HPh41Ph51Qh61fh73mo'h81pp;1p;2p;3p;5p;4g00Q]j17Tg00WYj26Tg00_Kj30j23Tg00TPj31Tg00X9j35Tg00D[j52Tg00Tmj44Tp,2StR0#7R1g00``R2P1[P0\0g00>VR1f4R3f1R4f0R5O2P3g00a@f3R6f2R7O1P4O3[]0^10f5P4P5O2P6P7P4P5O31620R8p,1BA0037P4f7A1204A5204P5O3X71X88D2eW3X01X10P2P61304P7C4eW2W6W5W4o"). Qed.

Lemma mspecL_sys {A} (n : node) (dec : resp -> option A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> node_noerr n mo) ->
  (forall s mo, P s mo ->
     forall rsp mo' evs, nstep n mo rsp mo' evs -> live mo' <= B /\ forall a, dec rsp = Some a -> Q a s mo') ->
  mspecL P (msys n dec) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h01ai001ah13mo1h21ri011rh32HQh43mo'h53rsph63evsh72moh81sh91Ah:1Hh;2HBh<2HPh=2Hnh>3Hsth?1Ph@1QhA3dechB1nhC1oi021ohD1pi031xp;1p;2p;5p;3p;4p200R0g0000R1p6051002p8P0g00a`R2p4p7210p8P0g00TPR3p4p710p8P0g00TmR4p605311001p8g00c5R5j12Tg00Q]j1LTg006ej2CTg008Cj1ETg008cj5DTg00:8j1?Tg00;Pj2>Tg00cWj21Tg00]Bj36Tg00;lR6j2@Tg00WYj20Tg00GOR7j13Tg002`j2=Tg00Ylj4<Tg00d9j1;Tg00d[j28Tg00L5j1:TP3j37Tg00X9j35TP1j59Tg00]\j2KTg00<Gj4BTg005Nj4JTg00D[j5ATP2j5Ij4HTP4j4GTg0047j3FTg00=@R4f1R2f0R13Fp=4g00?LR3f2R8#2[p,2StR9#LR:f3R;P:[g00>VR:P;P2P1O2f6R</C2[]7^89f4R=P2P1O2g00@`#ER>f:R?P=P8P2P1DD%?8p,1BR@'>RAf<RBf=RC#2f;RDP=O111C136P?P2f8REP=O3[]0'@[]6^4:^53[^7:^89f5RFP2P1O21CE2PDP=P8P2P1DDRG10C9RH#3RIP@P5PHf>RJ/09RK#3RL,=4P5PC%2KPDP;O1PJP9P1f7RMC<,1K%;Hn1011030002101000018K1,4L%:H,4In10110300021010000P8P7f?RH/09RLp-0RKP2g00HhRNPBf@RO?791A5O91P2O3n10110100020010100X1:X2ID9,@A[^6>^4:^53P=P8P2P1O3PMP<PFP=P;P8P2P1O7%2JPBP=O111J136PDP2PEP=O3[^0C,@AP6%?;/>@%2HPCPFO1RC11H136PBP2f9R6PFO3[^0J%?=/>@%3LRAP@P5PL10O9RI#3RP,=4P5PH%2IPCPOP9P1P6C<,1I%;Ln1011030002101000018I1,4P%:L,4An10110300021010000P=P7fARL/09PKP2PNPJfBRP?791A5P91P2O3n10110100020010100X1:X2AD9'@P1%?F/>@%2PRAPOPEO1RI11P136PHP2PBPEO3[^0L%?M/>@10P9RC#3RQP@P5PCfCRR/09RS#3RT,=4P5PP%2SPIPRP9P1PBC<,1S%;Cn1011030002101000018S1,4T%:C,4Qn10110300021010000PMP7fDRC/09RTPKP2PNPLfERS?791A5S91P2O3n10110100020010100X1:X2QD9P2PIPAP5PR%2S11S1762PPP2PHPDO3[^0C10S9RP#3RAP@P5PPfFRI/09RQ#3RU,=4P5PS%2QP2PIP9P1PHC<,1Q%;Pn1011030002101000018Q1,4U%:P,4An10110300021010000P?P7fGRP/09PKP2PNPCfHRV?791A5V91P2O3n10110100020010100X1:X2AD9]3P1%2IRA11I2RW11I136PRP2POPBO3[^0SP1P21KAWO2PUP@PIP9P2PHC<,8Q,4UPDP710V9PKP2PNPSfIRS?791A5S91P2O3n10110100020010100X1:X2UD9eW3X0CP1O1%2C%;C11C136PLP2PJP?O3[^0Rg00D?%3TRJP@%:T,4JP6P7PQPKP2PNPRA7P91A5P91P2O3n10110100020010100X1:X2JD9eW3n10110200021010000P2O1bCCBW3W;P2P1O2n2001000000121000000b0X>GX6>X4:X53CB1069R>P@P4%3>PEP510?9RG10D9RJ#3RP,=4P5P?%2JPEP1O1PDP9P1P=C<,1J%;Gn1011030002101000018J1,4P%3G%:G'4n10110300021010000X53CJP2PMA7D92A5D92P1O3X4:XD>R1DAeP>P@P9P6PEPMP8DIP2P1DAeW<X7:X89P<P;P9P<PFP=CHP8CGeW:W=W@W?WAXB4X90o"). Qed.

Lemma mspecL_if {A} (b : bool) (m1 m2 : M St A) (P : assn St) Q :
  (b = true -> mspecL P m1 Q) -> (b = false -> mspecL P m2 Q) -> mspecL P (if b then m1 else m2) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h02H1h12H2h21Ah31Ph41Qh51bi001bh62m1h72m2p;2p;1p;3p;4p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8P1j22Tg00Q]j14Tg00]Bj30TP2j41Tg00]\j23Tg00f4R2p,2StR1f1R3'2f2R4,21%41R5f4R6P5[g00fTR59026f6R7P4P6P3C1[f5R8g00g4R9502f7R:f3R;P6P4C1[P2f0R<=025f9R=P8P:P6C1[A0239f:R>P7P:P8C1[P>P7P2f;,21P4f8R4P:n0110000020000P8C1]1]0P7A0255P4P6P7P;C1R;[A0259P=P8P7P6C1R6[P31325O1W1W0A0295P;[A0299P6[P<1329O1W1W0n0110000020000P3P<O2W1W0W4W3W7W6W5X20o"). Qed.

Lemma mspecL_if_pre {A} (b : bool) (m1 m2 : M St A) (P : assn St) Q :
  mspecL (fun s mo => P s mo /\ b = true) m1 Q -> mspecL (fun s mo => P s mo /\ b = false) m2 Q ->
  mspecL P (if b then m1 else m2) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h02moh11sh22H1h32H2h41Ah52HPh61Ph71Qh81bi001bh92m1h:2m2h;3mo'h<1pp;2p;1p;3p;4p;5p200R0g00VGR1p4p7210p8P0g00D[R2p6051002p8P0g00TPR3p4p710p8P0g00TmR4p605311001p8P1j23Tg00Q]j1:Tg00]Bj32Tg00;lj21TP4j40Tg00WYj29TP3j38Tg00X9j37TP2j56Tg00]\j25Tg00<Gj44Tg00f4R2p,2StR3f1R4'3f2R1,33%:3R5f4R6P5[f5R5g00>VR7f3R8P4f0R9O2f6R:g00fTR;522'1W0X13P8P9C0P:P6P4P9O2f7R<g00g4R=522'1X07X13P8P4C0P5P4P9O2P2f;R>f9R?P4P9O2R@A221;'1X07X13P?P:C0f<f:RAP4P9O2A228='1X07X13P?P<C0f=/93RBp,1BP2f>,33P1P>PAn0110000020000P5O1P6PAf?RC?834A7C34P9O3X;7X<BD6]3]2P?PAf8R?P4P9O2RBA22;;RC'1X07X13P?P5C0P>A22;=,1@X07X13P?P:C0P4P6P8P?P6P8O2R4PCP1152;C4O3W3W2PAA22=;,1BX07X13P?P5C0P>A22==R>,1@X07X13P?P:C0P9P6P8P4P>P1152=C4O3W3W2n0110000020000P6P8O2W5X07X13P<P8P2133?P:P5P6n0110000020000P1C0eW3W2W7W6W:W9W8X40o"). Qed.

Lemma mspecL_exI {A X} (P : X -> assn St) (m : M St A) (Q : A -> assn St) :
  (forall x, mspecL (P x) m Q) -> mspecL (fun s mo => exists x, P x s mo) m Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h01xi001xh12moh21sh31Ah41Hh52H0h62HPh71Ph81Qh91Xh:1mh;3mo'h<1pp;1p;2p;4p;3p;5p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8g00Q]j17TP1j26TP2j40Tg00gTR2j21Tg00WYj25Tg00TPj34Tg00X9j33Tg00D[j52Tp201f0R1p,2StR3#7R4[f2R5,63f3R6P4[f5R4P6P1O1P5f1R7C0^06g00>VR8f6R9P9P1P5P7O3X09'1R:P2f7R2P2P1P6P5O3X02f9R;/53R<p,1BP9P6O1P5P2f;R6?437A3637P1O3X;8X<<D2P1P;P1P4f4O3P2P7P9P4P1O4W6X0;P7P1O2n2001000000120100000W5W1X23P4P:X18X23P5P7C0eW4W8W:W7W9X30o"). Qed.

Lemma mspecL_pure {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecL P m Q) -> mspecL (fun s mo => P s mo /\ phi) m Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Ah31Hh42H0h52HPh64Hphih71Ph81Qh91mh:3mo'h;1ph<3phip;1p;2p;4p;3p;5p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8g00Q]j17TP1j26TP2j40Tg00;lR2j21Tg00WYj25Tg00TPj34Tg00X9j33Tg00D[j52Tp,2StR1#7R3p-0f2R4,61f3R5P3[f5R3f4R6P4f1R7C0\4g00>VR8f6R9P7f0R:O2/13R;P2f7R2P4P7O2P9f9R</51R=p,1BP9P5O1P4P2f;R>?417A3>17P:O3X:8X;=D2P:P<P6P5O2P2P:P9P3P7O4X6<W5P7P:O2n2001000000120000000W4W0X11P3P;X08X11P4P7C0eW3W8W9W<W7X20o"). Qed.

Lemma mspecL_pure_l {A} (P : assn St) (phi : Prop) (m : M St A) (Q : A -> assn St) :
  (phi -> mspecL P m Q) -> mspecL (fun s mo => phi /\ P s mo) m Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Ah31Hh42H0h52HPh64Hphih71Ph81Qh91mh:3mo'h;1ph<3phip;1p;2p;4p;3p;5p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8g00Q]j17TP1j26TP2j40Tg00;lR2j21Tg00WYj25Tg00TPj34Tg00X9j33Tg00D[j52Tp,2StR1#7R3p-0f2R4,61f3R5P3[f5R3f4R6P4f1R7C0\4g00>VR8f6R9P7f0R:O2,13R;P2P9f7R2P4P7O2f9/51R<p,1BP9P5O1P4P2f;R5?417A3517P:O3X:8X;<D2P:f8f:P3P6O2P2P7P9P3P:O4W5W6P7P:O2n2001000000120000000W4W0X11P3P;X08X11P4P7C0eW3W8W9W<W7X20o"). Qed.

Lemma mspecL_pointwise {A} (P : assn St) (m : M St A) (Q : A -> assn St) :
  (forall s mo, P s mo -> mspecL (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspecL P m Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h02moh11sh21Ah31Hh42HPh51Ph61Qh71mh83mo'h92s'p;1p;2p;3p;4p200R0g00VGR1p4p7210p8P0g00TmR2p605311001p8g00Q]j16TP1j25Tg00]Bj30Tg00;lj23TP2j42Tg00]\j21Tg00<Gj44Tp,2StR2#6R1f1R3,52f2R4P1[g00>VR1f4R5P3f0R6O2f6A0235f3R79016'3X81X92P5P7C2[]0^12f5P3P6O2P7P4P3P6P4P3A0244A013311241113C4O6W4X01X12P5P7P4P3C2eW3W6W7W5X20o"). Qed.

Lemma mspecL_loop {X R} (body : X -> M St (X + R)) (I : X -> assn St) (Q : R -> assn St) :
  (forall x, mspecL (I x) (body x) (fun r s mo => match r with inl x' => I x' s mo | inr v => Q v s mo end)) ->
  forall fuel x, mspecL (I x) (mloop fuel body x) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h01si001sh12moh21xi011xh34fuelh41ri021rh51Hh62Hbh71Ih82IHh91Qh:1Rh;1Xh<1ah=4bodyh>1vi031vh?2x'i042x'p;2p;1p;4p;6p;3p;5p;9p200R0g00VGR1p4p7210R2p8P0g00gnR3p4p7210p8P0g00TmR4p605311001R5p8P0g00iDR6p605311001R7p8p201R8P2p8P8P3p4p73110p8P8P5p8P8g00jcR5p605311000p8P8P7p8P8P6p6054111000p8P8g00lAR7p605311000p8g00m`R2j22TP1j23Tg00Q]j19TP4j40TP3j61TP7j3:Tg00Nkj34TP5j58TP6l97Tg00n?j16Tg00n^j45Tf1R6p,2StR5f2R7/26'3[%95\7R3f4R4f5R1/24R9P7f0R:O1f3R;P:O1g00>VR<P2f8R=f7R>p-0R?P7f6R@P:P7P6O3P1P:P7P6O3n200110200021010410103W1X05X49C0]2g00o?R9P>P1P:O1P5P=P>P6P@P:E1P4C0^2>RAX39P4P:O1RB=:@;P@PBP5P>P@g00o^P1P:E1P;C0eX2@f9R;/2=RCP=P>P:O1P2f:RDP;135DP:P5f;REPDP4P;P:E1A45D:n200110000021010410102X0CP@P:O1R@P2f<R4PEP?P7PDP:P7P6O3RFP;P:P7P6O3n200110200021010410103X1<X05X4CP1PBP2PDP;PDP2f=P4P?P7PEP:P7P6O3PFn200110200021010410103X1<X05P2PEPD135EP:P5P4PEP1PDP:E1R4A45E:R2n200110000021010410102P>C0P:PBPEPEP7P6P:O3X1<X05P4P=C0eX?EP:O1PEP:PDP7P6P:O3R6X1<X05R4P=P:X56X1<X05D8PEP4P2P=C0eX>DP:O1n200110000021010110102X<CM97P=P@P5P;P=%67P>P:E1P1C0eX2=X8AX39P:C5W3W6X93W7W=X:8X;0o"). Qed.

Lemma mspecL_seq {A C} (m : M St A) (f : A -> M St C) (P R : assn St) (Q : C -> assn St) :
  mspecL P m (fun _ => R) -> (forall a, mspecL R (f a) Q) -> mspecL P (mbind m f) Q.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "h01ah11Ah21Ch32Hfh42Hmh51Ph61Qh71Rh81fh91mp;2p;1p;4p;9p200R0g00VGR1p4p7210R2p8P0p100XVR3p4p7210p8P0g00TmR4p605311001R5p8P0g00iDR6p605311001p8p201R7P2p8P7P3p4p73110p8P7P5p8P7P6p6054111000p8P1j21Tg00Q]j13TP4j40TP6l92Tp,2StR6f1R4'1f2R11161[%36R6f4R5P6[f6R3P1P5P1V3C0f7R2P2f3f5R8f0R9O1P1C0]0f8R:P2P3P8P5P5V:P1P4P4P9O1X0:M92W3W4W6X76W5W8W9X27X10o"). Qed.

Lemma mspecL_program_noerr {A} (P : assn St) (m : M St A) (Q : A -> assn St) s mo :
  mspecL P m Q -> P s mo ->
  forall {C} (f : A * St -> itree node (exc C)),
  (forall a s' mo', Q a s' mo' -> etwl B (f (a, s')) mo' (fun _ _ => True)) ->
  tsafe nstep node_noerr (ebind (m s) f) mo.
Proof.
ltac2:(KReplay.run1 (kr_t_LB_Logic ()) ["MSpecL"] "p'0h01ai001ah13mo'h23mo1h32s'h41Ah51Ch62HPh72HQh82Hfh92Hmh:1Ph;1Qh<2a0h=1fh>1mh?2moh@1pi011phA1si021sp;1p;2p;4p;5p;3p;8p;6p200R0g00VGR1p4p7210p8P0g00P@R2p6051002p8P0g00S2R3p6051002p8P0g00TmR4p605311001p8P0g00J`R5p4p7210p8p201R6g00D[R7p6051002p8P6P3p60521001p8P6g010=R8p6051001p8P6p100Bjp4p741110p8P6P5p4p73110p8g00Q]j1=TP1j2<TP4j47Tg00WYR4j24Tg00GOj1;Tg002`j28Tg00Ylj43TP7j50TP5j56Tg00TPj32Tg00X9j31TP2j85TP3j89TP8j6:Tp,2StR8#=R3f1R2,<8f2R5P3[g00>VR3f5R7f4R1f3R9P5C7P7P5P2O2f8R:/48g00=@R;%;2'8[f9R<P<P5P2f0R=O3P7p,1BR>P1f=R?P8P9P5C3O1P2g00HhV3R@V7D0[^13^38]0P5P>P;f:R;/48RAP5P:f6R:O1RBP2D6P7P@V5RCPAP5P>PBP2P7PCPAP>PBP7P<f<R<?282A1<82P=O3X13X@AP1P>P9P2O1P=P@V1D0X23X0AP1P:P7P9O3P4f;P8P;A2?82A1?82P=O3P:P>P7P5O1P2P@V:D0[^23P=P?f@R:P:P8P5P2C3R@728A1:8@P=O3f7P9P5P2P=O4W7X13X38X0?P2P=O2n2001101000120100102X<AG5G9E:W8W=X56W6W9W?XA8W;W>W:X40o"). Qed.

Fixpoint pure_tree {R} (t : itree node R) : Prop := match t with Ret _ => True | Vis _ _ => False end.

End MSpecL.

Arguments mspecL {St} B {A} P m Q.
