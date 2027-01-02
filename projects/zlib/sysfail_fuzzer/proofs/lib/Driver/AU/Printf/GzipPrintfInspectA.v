(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_irt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_rip. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_lib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_atoll.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_pcgModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_pcgWalkH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; mem_after_store_fast.
Local Ltac zs ::= zstep; norm_sub.
Local Ltac if_litF := lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota end.

Module PM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module MD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_pcgModel.

Section CANSEC1. Context {rc : runConstT}.

Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; try (rewrite le1_lit8 by lia); mem_after_store_fast.

Section PCW.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (FMT : Z) (fmt : list Z) (FRLO FRHI : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2320)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  Hypothesis A1 : a1 = Z_to_bv 64 FMT.
  Hypothesis FB : bytes_at asegs m FMT (zb fmt ++ [Z_to_bv 8 0]).
  Hypothesis FC : Forall (fun c => 0 < c < 256)%Z fmt.
  Notation L := (Z.of_nat (length fmt)).
  Hypothesis FIMG : (65536 <= FMT /\ FMT + L + 1 <= AddrAUS.img_hi)%Z.
  Hypothesis FSH : shclean m FMT (FMT + L + 1) FRLO FRHI.
  Hypothesis RFS : rng RNG (shad FRLO) (shad FRHI - shad FRLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).

  Notation W := [(bv_unsigned sp + -2320, bv_unsigned sp)]%Z.
  Notation SAVES := [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Notation PAT := 12297829382473034410%Z.
  Notation POST := (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  Local Notation INV := (I_pcgWalkH.INV ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo).
  Local Notation BL_ok := (I_pcgWalkH.BL_ok sp m lo FMT fmt ST LO KLO FIMG).
  Local Notation lregs := (I_pcgWalkH.lregs sp gp tp).
  Ltac hide_sec :=
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in FB; change (?P) with (sf_hide P) in LAY;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
  Ltac inv_open H := let cs := fresh "cs" in destruct H as (FRT & (cs & FRL & FRLs) & STM & ST1 & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1).
  Ltac prep IV :=
    inv_open IV;
    let B := fresh "B" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]);
    hide_sec.
  Ltac inv_close :=
    split; [eassumption|]; split; [eexists; split; eassumption|]; repeat (split; [eassumption|]); eassumption.

  Ltac br CC := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; clear -K CC; lia); [clear K].

  Ltac kz K := exfalso; try unfold S_FLAGS in *; try change 18446744073709551615 with (Z.ones 64) in K;
    rewrite ?Z.land_ones in K by lia; try change (2 ^ 64) with 18446744073709551616 in K; Z.div_mod_to_equations; lia.

  Ltac prem :=
    lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- mem_inv _ _ => first [assumption | eassumption | idtac "prem: mem_inv"; fail]
    | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by lia; prem
    | |- stk _ _ _ _ => first [assumption | eassumption | idtac "prem: stk"; fail]
    | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte _ _ = _ => first [eassumption | idtac "prem: find_byte"; fail]
    | |- rw_cells _ _ _ _ => first [eassumption | idtac "prem: rw_cells"; fail]
    | |- u8arr _ _ _ _ => first [eassumption | idtac "prem: u8arr"; fail]
    | |- bytes_at _ _ _ _ => first [eassumption | first [apply flags_bytes | apply jzt_bytes | apply ccss_bytes | apply aefg_bytes | apply dioux_bytes | apply cs_bytes | apply csb_bytes | apply ss_bytes | idtac "prem: bytes_at"; fail]; assumption]
    | |- Forall _ _ => first [exact flags_noz | exact jzt_noz | exact ccss_noz | exact aefg_noz | exact dioux_noz | exact cs_noz | exact csb_noz | exact ss_noz | assumption | idtac "prem: Forall"; fail]
    | |- _ = Z_to_bv 64 _ => first [reflexivity | idtac "prem: eq"; fail]
    | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RI | cbn; unfold sf_hide in *; lia] | eapply rng_sub'; [exact RSTK | unfold sf_hide in *; lia] | idtac "prem: rng"; fail ]
    | |- ?g => unfold sf_hide in *; first [lia | cbv; discriminate | cbn; lia | idtac "prem: other" g; fail]
    end.

  Notation dcellsW fw fp beg en lm0 lm1 t :=
    ([C4 fw; C4 fp; C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 en);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 lm0; C1 lm1; C1 t; CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  Notation dcellsP dyn fw fp beg en lm0 lm1 t :=
    ([C4 fw; C4 fp; C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 en);
     C1 (Z_to_bv 8 0); C1 dyn; C1 lm0; C1 lm1; C1 t; CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  Local Notation fmt_rdZ := (I_pcgWalkH.fmt_rdZ sp m lo FMT fmt ST LO KLO FB FIMG).
  Local Notation seg := (I_pcgWalkH.seg fmt).
  Local Notation seg_cons := (I_pcgWalkH.seg_cons fmt).
  Local Notation fmt0_range := (I_pcgWalkH.fmt0_range fmt FC).
  Ltac frd k c Hn :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        let H := fresh "RD" in pose proof (fmt_rdZ mc k c MIc MUc Hn) as H end end.

  Local Ltac walk_to x :=
      let stop := eval vm_compute in x in
      repeat lazymatch goal with
      | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 stop) _ _ _ _) => fail
      | |- evtF _ _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_litF
      | _ => zs; cbv beta; try change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)); rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia
      end.
  Local Ltac read_table table c offset :=
      walk_to constr:(AddrAUS.f__ZN11__sanitizer15internal_strchrEPKci);
      call istrchr_spec; [prem .. |];
      first [rewrite (istrchr_some _ table c offset eq_refl); rewrite ?unsigned_lit by (unfold S_CCSS, S_CSB, S_SS; lia) |
             rewrite (istrchr_none _ table c eq_refl)].
  Definition iconvc (t : Z) : Prop := t = 111%Z \/ t = 100%Z \/ t = 105%Z \/ t = 117%Z \/ t = 120%Z \/ t = 88%Z.
  Lemma ifacts : forall t, iconvc t ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte t B_CCSS = None /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte t B_AEFG = None /\ (exists ix, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte t B_DIOUX = Some ix)
    /\ (58 <= t < 256)%Z /\ t <> 109%Z /\ t <> 110%Z /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte t B_JZT = None /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte t B_FLAGS = None.
  Proof.
    intros t [-> | [-> | [-> | [-> | [-> | ->]]]]]; repeat split; try (cbv; reflexivity); try lia; eexists; cbv; reflexivity.
  Qed.

  Ltac cint_tail CC NF4 K DIR DIR2 DIR3 :=
    repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 AddrAUS.f__ZN11__sanitizer15internal_strchrEPKci) _ _ _ _) => fail | _ => zs; cbv beta; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia; try br CC end);
    call istrchr_spec; [ prem .. | ];
    rewrite (istrchr_none _ _ _ NF4);
    let hd10c := eval vm_compute in (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x10c) in repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 hd10c) _ _ _ _) => fail | _ => zs; try br CC end);
    chunk_join DIR DIR2; chunk_join DIR DIR3;
    unfold lregs in K; eapply K; [ inv_close | exact DIR | reflexivity ].

  Lemma inspect_integer : forall Q mc (lmn : nat) t fw fp beg en p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg en (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
    (lmn <= 2)%nat -> iconvc t ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc lmn t fw fp beg en p aq IV DIR Hl HC K. intros. unfold lregs. prep IV.
    destruct (ifacts _ HC) as (NF3 & NF4 & (ix & HF) & CR & N109 & N110 & _).
    pose proof (conj CR (conj N109 N110)) as CC.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem.
    rewrite (istrchr_none _ _ _ NF3).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs. zs. zs. zs.
    chunk_split DIR 8%nat DIR2. chunk_split DIR2 1%nat DIR3.
    destruct (Nat.eq_dec lmn 0) as [L0|L0].
    -
      subst lmn. cbn [lmb Nat.leb] in DIR2, DIR3.
      call_sp fgvs_spec. all: prem.
      cint_tail CC NF4 K DIR DIR2 DIR3.
    -
      replace (lmb lmn 1) with (Z_to_bv 8 108) in DIR2 by (unfold lmb; destruct (Nat.leb_spec 1 lmn); [reflexivity | lia]).
      call_sp fgvs_spec8. all: prem.
      cint_tail CC NF4 K DIR DIR2 DIR3.
  Qed.

  Lemma inspect_char : forall Q mc fw fp beg en p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg en (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 99)) ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc fw fp beg en p aq IV DIR K. intros. unfold lregs. prep IV.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    read_table B_CCSS 99%Z 0%nat.
    read_table B_CS 99%Z 0%nat.
    read_table B_CSB 99%Z 0%nat.
    read_table B_SS 99%Z 0%nat.
    read_table B_AEFG 99%Z 0%nat.
    walk_to (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x10c)%Z.
    unfold lregs in K. eapply K; [inv_close | exact DIR | reflexivity].
  Qed.
  Lemma inspect_length : forall Q mc (r lmn : nat) dyn t fw fp beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsP dyn fw fp beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    (lmn <= 2)%nat -> seg r (repeat 108%Z lmn ++ [t]) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte t B_JZT = None -> t <> 108%Z -> t <> 104%Z -> (0 < t < 256)%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216)
         (dcellsP dyn fw fp beg (FMT + Z.of_nat (r + lmn + 1)) (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (r + lmn + 1))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                              (Z_to_bv 64 (FMT + Z.of_nat r)) y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc r lmn dyn t fw fp beg aq IV DIR Hl H JZ N108 N104 Rt K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    assert (CC : (0 < t < 256 /\ t <> 108 /\ t <> 104)%Z) by lia.
    destruct lmn as [|[|[|lmn]]]; [ | | | lia]; cbn [repeat app lmb Nat.leb] in *.
    -
      destruct (seg_cons _ _ _ H) as [H0 _].
      frd r t H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ JZ).
      frd r t H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. br CC. zs. zs. br CC.
      frd r t H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs. br CC.
      replace (FMT + Z.of_nat (r + 0 + 1))%Z with (FMT + Z.of_nat r + 1)%Z in K by lia.
      eapply K; [inv_close | eassumption].
    -
      destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 _].
      assert (JL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte 108 B_JZT = None) by reflexivity.
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ JL).
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. if_litF.
      zs. frd (S r) t H1. replace (FMT + Z.of_nat (S r))%Z with (FMT + Z.of_nat r + 1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC.
      zs. frd (S r) t H1. replace (FMT + Z.of_nat (S r))%Z with (FMT + Z.of_nat r + 1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs. br CC.
      replace (FMT + Z.of_nat (r + 1 + 1))%Z with (FMT + Z.of_nat r + 2)%Z in K by lia.
      eapply K; [inv_close | eassumption].
    -
      destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 H2']. destruct (seg_cons _ _ _ H2') as [H2 _].
      assert (JL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_irt.find_byte 108 B_JZT = None) by reflexivity.
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ JL).
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. if_litF.
      zs. frd (S r) 108%Z H1. replace (FMT + Z.of_nat (S r))%Z with (FMT + Z.of_nat r + 1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. zs.
      frd (S (S r)) t H2. replace (FMT + Z.of_nat (S (S r)))%Z with (FMT + Z.of_nat r + 2)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs. br CC.
      replace (FMT + Z.of_nat (r + 2 + 1))%Z with (FMT + Z.of_nat r + 3)%Z in K by lia.
      eapply K; [inv_close | eassumption].
  Qed.

  Lemma inspect_star : forall Q mc (q : nat) c4 fw beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    seg q [46;42;c4] -> ~ (48 <= c4 <= 57)%Z -> c4 <> 42%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsP (Z_to_bv 8 1) fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                                 (Z_to_bv 64 (FMT + Z.of_nat (q + 2))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 (Z_to_bv 64 (46)) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat q)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc q c4 fw beg aq IV DIR PS ND N42 K. intros. unfold lregs. prep IV.
    destruct (seg_cons _ _ _ PS) as [_ P1].
    destruct (seg_cons _ _ _ P1) as [Pstar P2].
    destruct (seg_cons _ _ _ P2) as [Pchar _].
    destruct (fmt0_range _ _ Pchar) as [Rc _].
    zs. zs. if_litF.
    frd (S q) 42%Z Pstar. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia.
    zs. zs. if_litF. zs. zs.
    frd (S (S q)) c4 Pchar. replace (FMT + Z.of_nat (S (S q)))%Z with (FMT + Z.of_nat q + 2)%Z in RD by lia.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia.
    zs. zs. zs. if_cases C; zify_cond C; [|clear - C ND Rc; kz C].
    unfold lregs in K. replace (FMT + Z.of_nat (q + 2))%Z with (FMT + Z.of_nat q + 2)%Z in K by lia.
    eapply K; [inv_close | eassumption].
  Qed.
  Lemma inspect_star_string : forall Q mc fw fp beg en p aq (w : word),
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsP (Z_to_bv 8 1) fw fp beg en (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 115)) ->
    bytes_at asegs mc (bv_unsigned aq + 8) (le8 w) ->
    rng RNG (bv_unsigned aq + 8) 8 -> bv_unsigned aq + 16 <= 2^64 ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 16)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc fw fp beg en p aq w IV DIR Slot Range Bound K. intros. unfold lregs. prep IV.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    pose proof (bytes_at_ov_read _ _ _ _ 0 8 Slot ltac:(rewrite length_le8; lia)) as RD.
    change (firstn 8 (skipn (0 : nat) (le8 w))) with (le8 w) in RD. rewrite Z.add_0_r in RD.
    read_table B_AEFG 100%Z 0%nat.
    read_table B_CCSS 115%Z 2%nat.
    read_table B_CS 115%Z 0%nat.
    read_table B_CSB 115%Z 1%nat.
    read_table B_SS 115%Z 0%nat.
    walk_to (AddrAUS.f__ZL13printf_commonPvPKcS_ + 0x4a0)%Z.
    zs. rewrite ?unsigned_lit by lia. zs.
    zs. if_cases C; zify_cond C.
    all: try (zs; cbv beta; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8 by lia; zs; if_litF).
    all: unfold lregs in K; replace (bv_unsigned aq + 8 + 8)%Z with (bv_unsigned aq + 16)%Z by lia;
         eapply K; [inv_close | exact DIR | reflexivity].
  Qed.
End PCW.
End CANSEC1.
