(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/Canon.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 23 of its 92 lines of code are new or changed and 19 lines of the source are left out. *)


From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Canon () := "C46Stdlib5Lists4List2InC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib5Lists7ListDef3mapC4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixC4ELinuxProcessSemantics?LinuxProcessSem3Run=is_prefix_nilC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List8map_consI47Corelib4Init9Datatypes4list00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon6canonTc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon<canon_tracesI47Corelib4Init5Logic3and00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon9ctrace_ofI47Corelib4Init5Logic2or00K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init5Logic3and01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon9ct_eventsI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2eq00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I47Corelib4Init9Datatypes4bool00i99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon6ctrace00K47Corelib4Init9Datatypes4bool01I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02C45stdpp9bitvector;definitions7Z_to_bvK4ELinuxProcessSemantics?LinuxProcessSem5State5event02C46Stdlib5Lists4List7map_appc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon3evwK47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4prod00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon4evwsC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC46Stdlib5Lists4List9app_nil_rC46Stdlib5Lists4List9app_assocc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon9evws_consC46Stdlib5Lists4List=app_comm_consC47Corelib4Init9Datatypes8list_indK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Canon9zeros_outI47Corelib4Init9Datatypes3nat00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition evw (fd : Z) (bs : list Z) : list event :=
  map (fun b => WriteEv (Z_to_bv 64 fd) (Z_to_bv 8 b)) bs.

Record ctrace : Type := mkCTc { ct_chunks : list (Z * list Z); ct_code : Z }.

Definition mkCT (fd : Z) (bytes : list Z) (code : Z) : ctrace := mkCTc [(fd, bytes)] code.

Fixpoint evws (cs : list (Z * list Z)) : list event :=
  match cs with
  | [] => []
  | [c] => evw (fst c) (snd c)
  | c :: cs' => evw (fst c) (snd c) ++ evws cs'
  end.

Definition ct_events (fs : Fs) (ct : ctrace) : list event :=
  evws (ct_chunks ct) ++ [ExitEv (Z_to_bv 64 (ct_code ct)) fs].

Definition msg_usage (argv0 : list Z) : list Z := str "usage: " ++ argv0 ++ str " INPUT" ++ [10].
Definition msg_cannot_open (path : list Z) : list Z := str "cli: cannot open " ++ path ++ [10].
Definition msg_read_error (path : list Z) : list Z := str "cli: read error on " ++ path ++ [10].
Definition msg_too_big : list Z := str "cli: input >= 67108864 bytes, refused" ++ [10].
Definition msg_short_hdr : list Z := str "cli: input shorter than header" ++ [10].
Definition msg_cfg_overrun : list Z := str "cli: config_len overruns input" ++ [10].

Definition zeros_out (calls : nat) : list Z := concat (repeat [48; 10] calls).

Definition cfg_len (data : list Z) : Z := Z.land (znth data 0 + znth data 1 * 256) 0x7fff.

Definition cfg_calls (data : list Z) : nat :=
  let cfg := if 0 <? cfg_len data then znth data 2 else 0 in
  Z.to_nat (Z.land cfg 3 + 1).

Definition payload_of (data : list Z) : list Z := skipn (Z.to_nat (6 + cfg_len data)) data.

Definition harness_msg (payload : list Z) : list Z := harness_stderr the_zapi payload.

Definition call_chunks (M : list Z) (calls : nat) : list (Z * list Z) :=
  match calls with
  | O => []
  | S k => [(2, M); (1, [48; 10])] ++ repeat (2, M) k ++ [(1, zeros_out k)]
  end.

Definition file_trace (data : list Z) : ctrace :=
  let len := zlength data in
  if 67108864 <=? len then mkCT 2 msg_too_big 2
  else if len <? 6 then mkCT 2 msg_short_hdr 2
  else if len <? 6 + cfg_len data then mkCT 2 msg_cfg_overrun 2
  else mkCTc (call_chunks (harness_msg (payload_of data)) (cfg_calls data)) 0.

Inductive oclass : Type := OCFail | OCDir | OCFile (data : list byte).

Definition open_class (path : list Z) (fs : Fs) : oclass :=
  let p := map (Z_to_bv 8) path in
  if (path_max <=? length p)%nat then OCFail
  else match p with
       | [] => OCFail
       | _ :: _ => if path_eqb p dot_path then OCDir
                   else match fs_lookup fs p with
                        | None => OCFail
                        | Some data => OCFile data
                        end
       end.

Definition ctrace_of (argv : list (list Z)) (fs : Fs) (ok : bool) : ctrace :=
  if negb (Z.of_nat (length argv) =? 2) then mkCT 2 (msg_usage (nth 0 argv [])) 2
  else
    let path := nth 1 argv [] in
    match (if ok then open_class path fs else OCFail) with
    | OCFail => mkCT 2 (msg_cannot_open path) 2
    | OCDir => mkCT 2 (msg_read_error path) 2
    | OCFile data => file_trace (map bv_unsigned data)
    end.

Definition canon_traces (argv : list (list Z)) (fs : Fs) : list ctrace :=
  [ctrace_of argv fs false; ctrace_of argv fs true].

Definition canonT (argv : list (list Z)) (fs : Fs) : list event -> Prop :=
  fun tr => exists ct, In ct (canon_traces argv fs) /\ is_prefix tr (ct_events fs ct).

Lemma canonT_iff : forall argv fs tr,
  canonT argv fs tr <-> exists ok, is_prefix tr (ct_events fs (ctrace_of argv fs ok)).
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "p'0h02okh11Hh22Hph32cth43Hinh54argvh62fsh72trh81xi001xi011bp;1p;3p;2p;4p;7p-1g0000R0p4p710p8p1000Gp4p710R1g000dR2p4p710p8P1p1001@p4p710R3p8g001^R4p4p70R5p1002Lp4p7210p8P5g002hR6p4p710p8P5P1p8P5p1003^p4p710p8P5P3p8P5p1004Xp4p710p8P5p10055p4p7210p8g005Rj1=Tg0062j3:Tg007Ij27Tg008fR5j2;Tg009Aj36Tg00:[R3j28Tg00;5j49TP2j7BTg00;Oj2ATg00;ij3@Tg00<Cj3FTg00<]j4<Tg00=8j2?TP6j3>Tg00>RR6j2ETP0j3DTg00>lj3CTg00?FR0f4R2f3R1f2R7f1R8f0R936'?3>p=1g00@<R:/E9p=3g00@\R;?D89p=51?899>07p=0AC;89p=2g00B5R<9689p=4g00BU#=#=%=0A:789R0P7P1P2P1P9D1X0:R=#3[P8P7P1P7P9D1X0:#3R>A:178[P6P;1721,59A0719';X3;P1P2f5R?P2P9D1X0:#3P9f6R@/7?,59A02?9';P5f7R5/7@RA,58A0?@8P5f8RBf9RCPBP9D1X0:#3P917CB,51A0BC2P3f;RDf:REg00C3RF36/2?14DE/2?g00CSRE'8PDf<RGf=RHPGP9D1X0:#3P8A6GDF/2@P;A6HGFRIA0GH9f>RJf?RKf@RLPKP9D1X0:#3]2X3;A0DGIP:PHPJPKPJP9D1X0:RIPFP9C9W2P5P9P7FBW1P9O114GD/2@/8EP314HG/25PE%3IP914JH/2BP;14KJRIA0JK9PLfARGfBPGP9D1X0:#3]2X3;A0HJIP:PKPLPGPLP9D1X0:RLP<P9C9W2PCP9P2FBW1P9O1PE%3LP9n010000000X1EP9O1n200100000021000010000W1P9O1n200100000021000010000W2W4P8P9O2n2001000000120000000W1X3;P8P9O2n2001000000121100000X10P6P:P=A:217P9P:P?P@P5P@P9D1A:B5@[P914@?902?P;17B5,59A0@59';X3;RB145@R7157AR1A0?@7A65@FR5/271277R=/8E1A;79@=E3FP1eP9C<C9W2P2P?P@P?PFD1P;PBP5155ARAA0?@512551275/8E1A;53@PAeP9C<C9W2n0110100020000X8:P8P9O2n2001000000120100000X1>C<W7X64W5o"). Qed.

Lemma canonT_nil : forall argv fs, canonT argv fs [].
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "h04argvh12cth22fsp;1p;2p;3p;4g005Rj16Tg007Ij23Tg0000j30Tg00D0j14Tg00=8j25Tg002hj32Tg008fj2<Tg009Aj31Tg00>lj3;Tg00DPj3:Tg00;Oj27Tg00;ij38Tg003^j29Tg00<]j4>Tg00;5j4=Tg00BU#6#6g001^g00@\R0f0R1f2f1R2'3500g00?FR3%43R4152132'<X10g00C39121R5132190051515R69234A;055g00B59121%405:090051705381936C>C=W2W0o"). Qed.

Lemma evw_app : forall fd l1 l2, evw fd (l1 ++ l2) = evw fd l1 ++ evw fd l2.
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "h01bh12fdh22l1h32l2p;1p;2p;5p;3g005Rj15Tg00E0j10Tg00EUj14Tg00F3j22Tg00FYj28Tg00GOj57Tg004Xj33Tg00Gkj21Tg00>lj36Tg00BUR0%50R1P0g00?FR2g00I?#0#0#0R3#0#0#0#4f3'2%43f0R3'2'8X00f1R4P3D7%52f2R5A3043'11154115353236eX31W2W1o"). Qed.

Lemma evws_cons : forall c cs, evws (c :: cs) = evw (fst c) (snd c) ++ evws cs.
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "p'0h01ch12c'h22csh33cs0h41li001li011pp;1p;2p;3p;6g005RR0j17Tg00Idj2<Tg00DPj32Tg00JDj10Tg00KYj36Tg00L6j35Tg00Gkj24Tg004Xj31Tg00>lj33Tg00;Oj29Tg00D0j18Tg00LSj2;Tg001@j6:Tg00BUR1%71R2'<R3%73R4P0P3g00?FR0#7R5f2R6f0R7523#0A6126A5126'4R6%0751033P7P5f1R89612A5128'4R9A3567X451959%8091091;09E:%83R69238#0%069109535ef5R99612A5129'4A2387#0510,95X24X13P8P7O2n10110000020020101100W3W0o"). Qed.

Lemma evws_app : forall cs1 cs2, evws (cs1 ++ cs2) = evws cs1 ++ evws cs2.
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "h01lh13cs1h23cs2h32IHh41cp;1p;2p;3p;4p;6p;5g005Rj16Tg00Idj2ATg004Xj33Tg00JDj11Tg00>lj32Tg00D0j1=Tg00;Oj2:Tg00DPj35Tg00KYj39Tg00L6j37Tg00Gkj28Tg00M1j4<Tg001@j64Tg00MOj2;Tg00Nij4@Tg000dj6?Tg00OKj5>Tg00?FR0f1R1f0R233p=0g00BUR3%63R4'AR5#6R6P5%60R7A3512#1%11R8%12R9'032^26R:X16%=5#1/09,:7X26P6f3R;f2R<=352R=555R>f4R?=55;#1/08R@9279X06P7A934;A734;'8RA%1=RB'0A272@X07P7%1<R@,0ARCA934?A734?'8R?A35;1#1'01028527X07P710@9R410?2%1;,0?/08R8527X07P710C9RCA2728X071:7C10A4P0PAP@P9C<E4PBP1P2O1E4A55;<R1#11;;<E4%1>1;;=E4A3512P5P<P2P;C@E?X26X3:X16X45P2D>W1o"). Qed.

Lemma evws_one : forall fd bs, evws [(fd, bs)] = evw fd bs.
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "h02bsh12fdp;1p;2g005Rj10Tg00Gkj22Tg00;Oj21Tg00BUR0%00g00?F#0f1f0'2'1W0W1o"). Qed.

Lemma zeros_out_S : forall n, zeros_out (S n) = [48; 10] ++ zeros_out n.
Proof.
ltac2:(KReplay.run1 (kr_t_Canon ()) [] "h01np;1p;3p;2g005Rj18Tg00Omj13Tg00E0j10Tg00PRj11Tg00D0j17Tg00DPj32Tg00Q0j16Tg004Xj34Tg00;Oj25Tg00RJg00BUR0#8g00I?R1#3#0#0#0#0#1%01#3#0#1%70520520f0#6540'5W0o"). Qed.

