(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require GzipPrintfInspectA.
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
  Local Notation h_L_entryG := (I_pcgWalkH.L_entryG RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo FMT fmt FRLO FRHI MI ST LO KLO GOT SHB LAY A1 FB FC FIMG FSH RFS RI RSTK).
  Local Notation h_L_head := (I_pcgWalkH.L_head RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FIMG RSTK).
  Local Notation h_L_pct := (I_pcgWalkH.L_pct RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FC FIMG RI RSTK).
  Local Notation h_L_flags := (I_pcgWalkH.L_flags RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FC FIMG RI RSTK).
  Local Notation h_L_wid := (I_pcgWalkH.L_wid RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FC FIMG RI RSTK).
  Local Notation h_L_prc := (I_pcgWalkH.L_prc RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FC FIMG RI RSTK).
  Local Notation h_L_next := (I_pcgWalkH.L_next RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FC FIMG RI RSTK).
  Local Notation h_L_skip := (I_pcgWalkH.L_skip RNG sp gp tp F fc m lo FMT fmt ST LO KLO FB FC FIMG RI).
  Local Notation h_inspect_char := (GzipPrintfInspectA.inspect_char RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FIMG RI RSTK).
  Local Notation h_inspect_integer := (GzipPrintfInspectA.inspect_integer RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FIMG RI RSTK).
  Local Notation h_inspect_length := (GzipPrintfInspectA.inspect_length RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FIMG RI RSTK).
  Local Notation h_inspect_star := (GzipPrintfInspectA.inspect_star RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FB FC FIMG RI RSTK).
  Local Notation h_inspect_star_string := (GzipPrintfInspectA.inspect_star_string RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo FMT fmt ST LO KLO FIMG RI RSTK).

  Local Ltac segment E :=
    unfold I_pcgWalkH.seg; rewrite E; intros j x Hj;
    repeat (destruct j as [|j]; cbn in Hj; first [discriminate | solve [inversion Hj; reflexivity] | idtac]).
  Local Ltac open_call :=
    apply h_L_entryG; let l := fresh in let m1 := fresh in let dj := fresh in
    let iv := fresh in let cells := fresh in intros l m1 dj iv cells; intros;
    eapply h_L_head; [exact iv | exact cells | reflexivity |];
    let m2 := fresh in let iv2 := fresh in let cells2 := fresh in intros m2 iv2 cells2; intros.
  Local Ltac start_directive E i c ds suffix :=
    eapply (h_L_pct POST _ i c _);
    [ eassumption | eassumption | segment E | lia | lia |
      first [intros; exfalso; lia |
        intros; exists ds, suffix; repeat split; try (segment E); try discriminate; try (repeat constructor; lia); vm_compute; congruence] |];
    let m1 := fresh in let iv := fresh in let d1 := fresh in intros m1 iv d1; intros;
    unfold lregs; zs;
    replace (FMT + Z.of_nat i + 1)%Z with (FMT + Z.of_nat (S i))%Z by lia;
    replace (Z_to_bv 64 (FMT + Z.of_nat i)) with (Z_to_bv 64 (FMT + Z.of_nat (S i) - 1)) by (f_equal; lia).
  Local Ltac parse_width E i fl c1 wd c2 :=
    eapply (h_L_flags POST _ _ fl (S i) c1 _);
    [ eassumption | eassumption | reflexivity | segment E | repeat constructor; discriminate | reflexivity | lia |]; intros;
    eapply (h_L_wid POST _ (S i + length fl)%nat wd c2 (FMT + Z.of_nat i) _);
    [ eassumption | eassumption | segment E | repeat constructor; lia | lia | lia | vm_compute; congruence |];
    let m2 := fresh in let fw := fresh in let iv := fresh in let d2 := fresh in intros m2 fw iv d2; intros.
  Local Ltac ordinary_precision E q c :=
    eapply (h_L_prc POST _ q None c _ _ _);
    [ eassumption | eassumption | split; [segment E | lia] | lia | lia |];
    let m3 := fresh in let iv := fresh in let d3 := fresh in intros m3 iv d3; intros.
  Local Ltac parse_length E q c :=
    eapply (h_inspect_length POST _ q 0%nat _ c _ _ _ _);
    [ eassumption | eassumption | lia | segment E | reflexivity | lia | lia | lia |];
    let m4 := fresh in let iv := fresh in let d4 := fresh in intros m4 iv d4; intros.
  Local Ltac continue_text i :=
    let m5 := fresh in let cs := fresh in let iv := fresh in let cells := fresh in let sz := fresh in
    intros m5 cs iv cells sz; intros;
    eapply (h_L_next _ _ i _); [ exact iv | exact cells | exact sz | | ].
  Lemma inspect_fixed_char (E : fmt = [37;99]) :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 AddrAUS.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    open_call. start_directive E 0%nat 99%Z (@nil Z) 0%Z.
    parse_width E 0%nat (@nil Z) 99%Z (@nil Z) 99%Z.
    ordinary_precision E 1%nat 99%Z. parse_length E 1%nat 99%Z.
    eapply h_inspect_char; [eassumption | eassumption |].
    continue_text 2%Z; rewrite E; cbn; lia.
  Qed.
  Lemma inspect_fixed_integers (E : fmt = [37;48;56;120;58;37;111]) :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 AddrAUS.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    open_call. start_directive E 0%nat 48%Z [48;56]%Z 120%Z.
    parse_width E 0%nat [48]%Z 56%Z [56]%Z 120%Z.
    ordinary_precision E 3%nat 120%Z. parse_length E 3%nat 120%Z.
    eapply (h_inspect_integer POST _ 0%nat 120%Z); [eassumption | eassumption | lia | unfold GzipPrintfInspectA.iconvc; tauto |].
    continue_text 4%Z; [rewrite E; cbn; lia|].
    intros before_end. intros.
    eapply h_L_head; [eassumption | eassumption | eassumption |].
    intros mc5 IV5 DIR5. intros.
    pose proof IV5 as saved. destruct saved as (_ & _ & _ & _ & MU5 & _ & MI5 & _).
    eapply (h_L_skip POST _ 1%nat 4%Z _); [exact MI5 | exact MU5 | lia | rewrite E; cbn; lia | |].
    { intros j c bound ch. assert (j = 4%nat) by (cbn in bound; lia). subst j. rewrite E in ch. injection ch as <-. lia. }
    intros. start_directive E 5%nat 111%Z (@nil Z) 0%Z.
    parse_width E 5%nat (@nil Z) 111%Z (@nil Z) 111%Z.
    ordinary_precision E 6%nat 111%Z. parse_length E 6%nat 111%Z.
    eapply (h_inspect_integer POST _ 0%nat 111%Z); [eassumption | eassumption | lia | unfold GzipPrintfInspectA.iconvc; tauto |].
    continue_text 7%Z; rewrite E; cbn; lia.
  Qed.
  Lemma inspect_fixed_string (E : fmt = [37;46;42;115]) (w : word)
    (slot : bytes_at asegs m (bv_unsigned a2 + 8) (le8 w))
    (apart : bv_unsigned a2 + 16 <= lo \/ bv_unsigned sp <= bv_unsigned a2)
    (range : rng RNG (bv_unsigned a2 + 8) 8) (bound : bv_unsigned a2 + 16 <= 2^64) :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 AddrAUS.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    open_call. start_directive E 0%nat 46%Z (@nil Z) 0%Z.
    parse_width E 0%nat (@nil Z) 46%Z (@nil Z) 46%Z.
    eapply (h_inspect_star POST _ 1%nat 115%Z); [eassumption | eassumption | segment E | lia | lia |].
    intros mc3 IV3 DIR3. intros. parse_length E 3%nat 115%Z.
    eapply (h_inspect_star_string POST _ _ _ _ _ _ _ w); [eassumption | eassumption | |exact range | exact bound|].
    { eapply bytes_at_transport; [exact slot | |].
      - match goal with H : INV _ |- munch _ m ?m2 =>
          match goal with IV : INV m2 |- _ => exact (proj1 (proj2 (proj2 (proj2 (proj2 IV))))) end end.
      - rewrite length_le8. cbn [disjoint_from]. clear - apart LO. lia. }
    continue_text 4%Z; rewrite E; cbn; lia.
  Qed.
End PCW.
End CANSEC1.
