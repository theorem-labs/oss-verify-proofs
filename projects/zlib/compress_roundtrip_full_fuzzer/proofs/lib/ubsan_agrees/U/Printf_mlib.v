(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Printf_mlib () := "I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree5itree00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree9itree_indC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree4bindC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree4implK99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree5itree01K99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree5itree02C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree4nretI47Corelib4Init5Logic3and00K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib4Exec8evt_monoI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree4respC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad1Mc99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1U;Printf_mlib=impl_bind_extc99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1U;Printf_mlib?impl_bind_assocc99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees1U;Printf_mlibCimpl_bind_assoc_revC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree5epostC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad5mbindC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad5implMC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Nodes7at_nodeI47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree3Exc3exc00C47Corelib4Init9Datatypes3sndK47Corelib4Init9Datatypes4prod01K:9OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5ITree3Exc3exc01I99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees3Lib5Nodes4node00C99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad4mretC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad4munrC99OSSVerify6Proofs4zlibNcompress_roundtrip_full_fuzzer3lib<ubsan_agrees4Spec5Monad9implM_unr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Section ImplLaws.
  Variable segs : list Segment.
  Context {node : Type}.
  Variable atn : node -> machine_state -> Prop.

  Local Notation impl := (ITree.impl segs atn).
  Local Notation bind := (ITree.bind node).

  Lemma impl_bind_ext : forall {A B} (t : itree node A) (f g : A -> itree node B) Q ms,
    (forall r ms', impl (f r) Q ms' -> impl (g r) Q ms') ->
    impl (bind t f) Q ms -> impl (bind t g) Q ms.
  Proof.
    induction t as [r|n k IH|k IH]; intros f g Q ms Hfg H; cbn [bind] in *.
    - apply Hfg. exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. eapply IH; [exact Hfg | apply Hk].
    - cbn in H |- *. destruct H as [bs H]. exists bs. eapply IH; [exact Hfg | exact H].   (* gzio: Pick *)
  Qed.

  Lemma impl_bind_assoc : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C) Q ms,
    impl (bind t (fun x => bind (f x) g)) Q ms -> impl (bind (bind t f) g) Q ms.
  Proof.
    induction t as [r|n k IH|k IH]; intros f g Q ms H; cbn [bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
    - cbn in H |- *. destruct H as [bs H]. exists bs. apply IH. exact H.   (* gzio: Pick *)
  Qed.

  Lemma impl_bind_assoc_rev : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C) Q ms,
    impl (bind (bind t f) g) Q ms -> impl (bind t (fun x => bind (f x) g)) Q ms.
  Proof.
    induction t as [r|n k IH|k IH]; intros f g Q ms H; cbn [bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
    - cbn in H |- *. destruct H as [bs H]. exists bs. apply IH. exact H.   (* gzio: Pick *)
  Qed.

  Inductive teq {A} : itree node A -> itree node A -> Prop :=
  | teq_ret : forall r, teq (Ret r) (Ret r)
  | teq_vis : forall n k k', (forall x, teq (k x) (k' x)) -> teq (Vis n k) (Vis n k')
  | teq_pick : forall k k', (forall bs, teq (k bs) (k' bs)) -> teq (Pick k) (Pick k').   (* gzio *)

End ImplLaws.

Section MonadLaws.
  Variable segs : list Segment.
  Context {St : Type}.
  Local Notation implM := (Monad.implM segs).
  Local Open Scope mspec_scope.

  Lemma implM_assoc : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) s Q ms,
    implM (mbind a (fun x => mbind (b x) k)) s Q ms -> implM (mbind (mbind a b) k) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_mlib ()) ["MonadLaws"] "p'0h01ri001rh11pi011ph23ms'h31xh42Hxh51Ah61Bh71Ch81Hh91Qh:1ai021ah;2a0h<1bh=1kh>2msh?1si031sh@2s1i041ep;2p;5p;7p;1p;3p;4p;<p,2StR0p4p300R1g00>MR2p4p710p8P1g00?bR3p6054111002R4p8P1P3p60551111001R5p8P1g00AFR6p6054111003R7p8P1P6p60551111002R8p8P1P6p605611111001R9p8P1p100BlR:p6054111003p8P1P:p60551111002p8P1P:p605611111001p8P1g002fR:p4p7210R;p8P1P:p4p73110R<p8P1g00DVR=p4p7210p8P1g004=R>p4p741110R?p8P1g00E3R1p4p710R@p8p200RAP2p4p7210RBp8PAP4p8PAP7p8PAg00FKR7p4p7210R4p8PAP=p4p710RCp8p201RDPBp8PDP4p8PDP8p8PDP7p4p73110R8p8PDP;p8PDPCp8p202R;PBp8P;P5p8P;P8p8P;P9p8P;P<p8P;PCp8P;g00GdRCp4p73110p8P;P?p8P;P@p8P2j2<TP7j59TPCj7:Tg00I=j1=Tg00JWRCj23Tg00K7R7j12TP=j31Tg00LSj30TP1j28Tg00M0j4;TP3l<DTP6l<CTg0000j2BTg00MPj1ATg005Tj3?TP:j5>TP>j7@Tg00NlR>f0R:'Bp=7f1R6%A:5?>p=6P>f3R3f2R1P6P:D>p=4P>f5R=f4R2P3P1P6P:F@p=51<011<03\3R@g00;oR?p-0[\0\2P0p,4segsR<f6R9P0f8R8P9P=P0P8f7R5P=P:O1P2D9X38D9P1P6P:F:P<P>%=<RBf9R4/30RE#2RF1380RG#2RH1350RI#2RJP9P3O1RKP7f:RL/30RM%2MRN#7P:16FEROP5f;RP?10:RQA0P0:RRO2RSn10110000020010102RTX0FRUP7PE%7FRVP:16HGRGP9A1L0:RWA0L0:RXO2n10110000020010102X0HP3A180:A080:O2X1I,8IRIP6P<P>PBPFPJPKP7PMPVP:PGPNPFPSP713P0RS%2SRG#7RVP:16NMRKP8f<RJ?10:R>A0J0:RYO2n10110000020010102X0NC4n10110000020010102X0FPFPHPTPUC4X3FPIP6P7PMP<PBPNP713J0RIPVP6PK%2IRUPGP4f=RT?10:RHA0T0:RZO2R[P713T0R\%2\R]#7R^P:16UIR_PLf>R`?10:RaA0`0:RbO2Rcn10110000020010102X0URdC4Ren10110000020010102P9PQPRO2X1M,8MRMP:E5P<PBPGPUPGP7P\P^P1P_Pcn10110000020010102PdC4P5P>PYO2X1S,8SP6E5[^2?P:P<PBPFPOP=PWPXO2X1E,8EREP:E5P:P<PBPNPGPN16GSRXP7PI%7URWP:PXP[n10110000020010102X0GROC4PMP6E5eW4X2?PCPJP0P<PBPUP]PUPLA1`06A0`06O2P713`0RL%2LRU#7P:16]\PPf?RC?10:A0C0:O2n10110000020010102X0]C4P8PHPZO2X1I,8IP:E5P<PBP]PUP]PPA1C01A0C01O2P713C0R]%2]RZ#7P:16ULPJf@RL?10:RHA0L0:RYO2n10110000020010102X0UC4P4PaPbO2X1\,8\P6E5[^2?P:P<PBPZ13L0RL#2R\PZPTfARTPTP0P1P6C;RZ710A0T0ZO2P713T0RZ%2ZRb#7P:16\LP`fBRa?10:A0a0:O2n10110000020010102X0\C4PPPHPYO2X1],8]P:E5P:P<PBP\PbP\P`PaP0P3P1C;R\91a0A0a0\O2P713a0Ra%2a#7P:16bZPCfCRC?10:A0C0:O2n10110000020010102X0bC4PJA1T0:A0T0:O2X1L,8LP6E5eW4X2?X@0X3`P6P:O2n2001101000120102103X;SP:O1n10110400020011102X0FP<PBPFP7PIPVP:PKPen10110000020010102X0GP6O1PEP:E5P<PBPNPGPNP7PIPWP1PXP[n10110000020010102POC4PMP6E5[^2?^0FeP:M<DM<CP0P<P5P0P8P5P0P4P8P9P=D9P2D9P3P1P6F:eW8X>?W9X?0X=@W<W:X7;X6DX5Ao"). Qed.

  Lemma implM_assoc_rev : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) s Q ms,
    implM (mbind (mbind a b) k) s Q ms -> implM (mbind a (fun x => mbind (b x) k)) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_mlib ()) ["MonadLaws"] "p'0h01ri001rh11pi011ph23ms'h31xh41Hh52Hxh61Ah71Bh81Ch91Qh:1ai021ah;2a0h<1bh=1kh>2msh?1si031sh@2s1i041ep;2p;5p;7p;1p;3p;<p;4p200R0g00>MR1p4p7210R2p8P0g00?bR3p6054111002p8P0g00FKR4p4p7210R5p8P0g00BlR6p6054111003p8P0g00DVR7p4p710R8p8p201R9P2p8P9P5p8P9P4p4p73110R5p8P9P6p60551111002p8P9g002fR:p4p7210p8P9P8p8p202R;P2p8P;P3p60551111001p8P;P5p8P;P6p605611111001p8P;P:p4p73110p8P;P8p8P;g00GdR8p4p73110p8P;g004=R5p4p741110p8P;g00E3R2p4p710p8P1j2;TP4j59TP8j7:Tg00I=j1>Tg00JWR8j22Tg00K7R4j13TP7j31Tg00LSj30TP2j28TP6l<=Tg00M0j4<TP3l<DTg0000j2CTg00MPj1BTg005Tj3ATP:j5?TP5j7@Tg00NlR5f0R:'Cp=7f1R3%B:5A5p=6P5f3R6f2R2P3P:D?p=4P5f5R7f4R1P6P2P3P:F@p=5p,2StR</;21;<6\6R=g00;oR>p-0[\<\1P<p,4segsR?f6R@P<f7RAP@P<f8RBPAP7P1D9P6D9P2P3P:F:P?P5%>?RCf9RD/2<RE#3RF12B<RG#3RH12A<RI#3RJP@P6O1RKP4f:RL/2<RM%3MRN#7ROP:16FERPPAf;RQ?1<:RRA0Q<:RSO2n10110000020010102RTX0FRUP4PE%7FP:16HGP@A1L<:A0L<:O2n10110000020010102X0HP6A1B<:A0B<:O2X1I,8IRIP3P:M<=P?PCPJPFPJPKPFPHPTPUC4X3FC4PIP3E5P?P5PCPNPHPAP1O1PNPFP412Q<RF%3FRH#7P:16NMPBf<R5?1<:RIA05<:RUO2RTn10110000020010102RKPKX0NC4X3NP4PFPOP:PPPHPNPTP4125<RT%3TRP#7ROP:16HFRKPDf=RJ?1<:REA0J<:RVO2n10110000020010102X0HRWC4n10110000020010102X0NP1A1D<:A0D<:O2X1G,8GP2P4PFP?PCPHPPPHP412J<RG%3GR1#7RXP316PTRYPLf>RZ?1<:R[A0Z<:R\O2R]n10110000020010102P4PGPXP:PYP]n10110000020010102R^X0PR_C4PAPIPUO2X1F,8FRFP:E5P?PCPPP412Z<RUPXP2PY%3URYP1PQf?RX?1<:RIA0X<:R`O2RaP412X<Rb%3bRc#7P:16YUP5f@Rd?1<:A0d<:O2n10110000020010102X0YReC4n10110000020010102PBPEPVO2X1T,8TP3E5[^2>P:P?PCPNPHPNPKPWC4P@PRPSO2X1M,8MRMP:E5P:P?PCPHPKPFP3E5eW5X2>P8PJP<P?PCP1PYP1PQA1X<3A0X<3O2PeC4PDP[P\O2X1G,8GP:E5P?PCPYPcPYP5A1d<2A0d<2O2P412d<R\%3\R[#7P:16cbPJfARb?1<:ReA0b<:RQO2n10110000020010102X0cC4PLPIP`O2X1U,8UP3E5[^2>P:P?PCP[12b<Rb#3R`P[PZfBRZPZP<P2P3C<R[71<A0Z<[O2P412Z<R[%3[RI#7P:16`bPXfCRL?1<:A0L<:O2n10110000020010102X0`C4P5PePQO2X1\,8\P:E5P:P?PCP`PIP`PXPLP<P6P2C<R`91L<A0L<`O2P412L<RL%3L#7P:16I[PdfDRd?1<:A0d<:O2n10110000020010102X0IC4PJA1Z<:A0Z<:O2X1b,8bP3E5eW5X2>X@<X3XP3P:O2n2001101000120102103X;TP:O1n10110400020011102X0NP?PCPNPPPHP^P_C4X3PP3O1PMP:E5P?PCPHP4PGPOP2PKP1PPP]P4PU%7YP:161GPan10110000020010102X01C4n10110000020010102PFP3E5[^2>^0NeP:M<Db4P<P?PAP<PDPAP@P<PDPBP@P:O1P7D9X3DD9P6P2P3F:eW4X>>W9X?<X==W<W:X8;X79X60o"). Qed.

  Lemma implM_ret_l : forall {A B} (v : A) (k : A -> M St B) s Q ms,
    implM (k v) s Q ms -> implM (mbind (mret v) k) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_mlib ()) ["MonadLaws"] "h01Ah11Bh21Qh31kh42msh51sh61vp;2p;7p200R0p100PEp4p7210p8P0p100FKR1p4p7210p8p201R2g00>MR3p4p7210p8P2P1p4p73110p8P2g00GdR1p4p73110p8P3j21TP1j70Tf1R1f2R3p,2StR4/13[f3R5g00;oR6p-0[\4[P4p,4segsf5P5f4O1P3P1f0R1F0P1UX46W2X54W3W6X12X00o"). Qed.

  Lemma implM_ret_l_rev : forall {A B} (v : A) (k : A -> M St B) s Q ms,
    implM (mbind (mret v) k) s Q ms -> implM (k v) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_mlib ()) ["MonadLaws"] "h01Ah11Bh21Qh31kh42msh51sh61vp;2p;3p;5p;7p200R0g00PER1p4p7210p8P0g00FKR2p4p7210p8p201R3g00>MR4p4p7210p8P3P2p4p73110p8P3g00GdR5p4p73110p8P4j23TP1j32TP2j50TP5j71Tf1R5f2R2p,2StR1/32[f3R4g00;oR6p-0[\1[P1p,4segsf5R7P1f6R8P7f49218P4D0P2P5f0R5F1P5UX46W2X51W3W6X13X00o"). Qed.

  Lemma implM_unr_l : forall {A B} (k : A -> M St B) s Q ms, implM (mbind munr k) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_mlib ()) ["MonadLaws"] "h01Ah11Bh21Qh31kh42msh51sp;2p;6p200R0p100FKR1p4p7210p8P0p100Q]p4p7210p8p201R2g00>MR3p4p7210p8P2P1p4p73110p8P2p100Gdp4p73110p8P2g00S5R1p4p73110p8P3j21TP1j60Tf1R1p,2StR3/11[f2R4g00;oR5p-0[\3[P3p,4segsf4P4P1f0E0X45W2X53W3X12X00o"). Qed.

  Lemma implM_bind_ext : forall {A B} (a : M St A) (f g : A -> M St B) s Q ms,
    (forall x s' ms', implM (f x) s' Q ms' -> implM (g x) s' Q ms') ->
    implM (mbind a f) s Q ms -> implM (mbind a g) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_mlib ()) ["MonadLaws"] "p'0h01pi001ph13ms'h21ri011rh32Hxh41xh51Ah61Bh71Hh83Hfgh91Qh:1ai021ah;2a0h<1fh=1gh>2msh?1si031sh@2s'hA2s1i041ep;2p;7p;5p;1p;3p;4p;<p200R0g00>MR1p4p7210R2p8P0g00?bR3p6054111002p8P0g00FKR4p4p7210p8P0g00DVR5p4p710R6p8p201R7P2p8P7P3p60551111001p8P7P4p4p73110p8P7P6p8P7g00GdR6p4p73110p8P7g004=R2p4p741110p8P7g00E3R8p4p710p8P1j2:TP6j78TP4j5;Tg00I=j1=Tg00JWR4j22Tg00K7R6j13Tg0000j29Tg00MPj17Tg005Tj36TP5j30Tg00LSj31TP8j24Tg00M0j4<TP3l<?TP2j7>Tg00NlR2f5R3f4R8f3R5f2R1f1R9f0R:F>p=5p,2StR;/:91:;1\11:;5\5g00;oR<p-0[\;\8f7R=P;p,4segsR>f9R?P=P1O1P9P8P:F8P;P>f:R@P=P5O1P1P3P9F8[^1<^@;]4P;P>P=P;f8RAP=f6RBP3D;P5P1P9F8P>P2%=>RC12?;RD#3RE12A;RF#3P=P8O1P612@;RG%3GRH,92RIP:%7D962ERDPAf;RJ?0;:RKA1J;:RLO2n10110100020010102X2EP6PGPIP:PDP=PKPLO2n10110100020010102X2EP8A0?;:A1?;:O2X0F,4FP1P6PGP>PC12J;RF#3RDP6f<RI/2;RM%3MRN,92P9%7F962DROP@f=RP?0;:RQA1P;:RRO2n10110100020010102P=A0I;:A1I;:O2X0F,4FRSP:E5P>PCPNP612P;R6%36RT,92P1%7M962NP@f>RN?0;:RUA1N;:RVO2n10110100020010102PAPQPRO2X0M,4MP9E5[^1<P:P>PCPH%7G962HPBPKPLO2X0G,4GP:E5P:P>PCPDPOPSP9E5eW3X1<P4PIP;P>PCPTPJA0N;9A1N;9O2P?PUPVO2X06,46P:E5P>PC12N;R6#3PJf?RJ?0;1A1J;1O2P@A0J;:A1J;:O2X06,46P9E5[^1<P:P>PCf@/2;R6#3PNfARJPJP;P1P9C<RV70;A1J;VO2PIA0J;:A1J;:O2X06,46P:E5P@P5P1P9P:O4P>PC12J;RJ#3PNfBRCPCP;P5P1C<R@70;A1C;@O2PPA0C;:A1C;:O2X0J,4JP9E5eW3X1<XA;X4NP9P:O2n2001100000120102103X;FP:O1n10110400020010102X2EP:M<?P;P>PAP;P?PAP=P3D;P8P5P1F8eW7W8X><W9X?;W=W<W:X67X50o"). Qed.

End MonadLaws.

Ltac massoc :=
  repeat lazymatch goal with
  | |- Monad.implM _ (mbind (mbind _ _) _) _ _ _ => apply implM_assoc
  | |- Monad.implM _ (mbind (mret _) _) _ _ _ => apply implM_ret_l
  end.
